/*
 * Rosetta/FEX-friendly replacement for the SA Mod Loader FunctionHook pattern
 *
 * Copyright 2026 the Whisky contributors
 *
 * This library is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public
 * License as published by the Free Software Foundation; either
 * version 2.1 of the License, or (at your option) any later version.
 *
 * This library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
 * Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with this library; if not, write to the Free Software
 * Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA 02110-1301, USA
 *
 * Enabled per process with WINE_SMC_HOOK_FIX=1 (see build_module() in
 * loader.c). Only 32-bit modules are scanned.
 */

#include <stdarg.h>
#include <stdio.h>

#include "ntstatus.h"
#include "windef.h"
#include "winnt.h"
#include "winternl.h"
#include "wine/debug.h"
#include "ntdll_misc.h"

#ifdef __i386__

WINE_DEFAULT_DEBUG_CHANNEL(smcfix);

/*
 * smcfix: stop the SA Mod Loader FunctionHook::Original() pattern from
 * rewriting code on every call.
 *
 * FunctionHook::Original() (x-hax/sadx-mod-loader, FunctionHook.h), inlined
 * into every mod and into the loader itself, copies the hooked function T's
 * original five bytes back over T, calls T, then writes the hook jump back.
 * That costs a few cycles on an x86 CPU. Under a binary translator (Rosetta,
 * FEX, box64) every one of those writes invalidates T's translation, so a hook
 * called per model per frame retranslates code thousands of times per frame.
 *
 * Matching. The template is recognised by what it does, not by exact bytes:
 * starting at an instruction that loads T's address into a register (an
 * immediate, or a load from the hook object's origaddr field), the next ~40
 * instructions are followed symbolically, looking for
 *     save    mov X, [R] ; mov x8, [R+4]                 (R holds T)
 *     unhook  mov [R], <dword of OB> ; mov [R+4], <byte OB+4>
 *     call    the original
 *     rehook  mov [R], X ; mov [R+4], x8
 * where OB is wherever the original bytes are kept. The instructions that put
 * T into a *store base* register are the only ones patched; the call is left
 * alone.
 *
 * Patching. Each such load becomes "call stub". The first time any of a hook's
 * stubs runs (necessarily inside Original(), so the hook is installed), the
 * hook is set up:
 *   - T must currently jump straight to this hook: to hookaddr when the object
 *     has one, otherwise into the function that contains the Original() site.
 *     That rules out converting an inner hook of a chain, which an outer,
 *     unconverted hook could later bypass.
 *   - only one converted hook per T.
 *   - T's first five bytes are rewritten once to jump to a dispatcher: while
 *     the shadow slot D holds the original bytes (an Original() call is in
 *     progress) it runs a trampoline of the original code, otherwise it jumps
 *     to the hook. That is the template's process-wide "unhooked during the
 *     call" behaviour.
 *   - every patched load of that hook is rewritten to "mov reg, D", so the
 *     template's own writes land in D, which is data.
 * If setup is refused, the loads are restored and the template keeps writing
 * T itself, exactly as before. Sites the matcher does not recognise are never
 * touched and keep working, because their writes save and restore whatever T
 * holds, including the dispatcher jump.
 *
 * Everything here is freestanding (no CRT) so it can live in Wine's ntdll.
 */
struct smcfix_host
{
    void (*log)(const char *format, ...);
    unsigned char *(*alloc_code)(unsigned int size);              /* RWX, zeroed */
    void (*write_code)(void *dst, const void *src, unsigned int size);  /* unprotect, copy, restore, flush */
    void (*flush)(const void *address, unsigned int size);
};

struct hook_record;
static int smcfix_insn_length(const unsigned char *code, int *rel_kind, int *rel_offset);
static void __stdcall smcfix_setup(struct hook_record *r);

#define MAX_HOOKS 512
#define MAX_DEFS  1024

struct hook_record
{
    unsigned int  ob;              /* where the original five bytes live */
    unsigned int  t_imm;           /* T, when the template embeds it ... */
    unsigned int  t_ptr;           /* ... or the address of the origaddr field */
    unsigned int  h_ptr;           /* the hookaddr field, when the object has one */
    unsigned int  site_hint;       /* an Original() site, for the outermost check */
    unsigned int  target;          /* T, once set up */
    unsigned int  hook_slot;       /* where the dispatcher sends ordinary calls */
    volatile long state;           /* 0 new, 1 ready, 2 refused */
    volatile long lock;
    unsigned char shadow[8];       /* D */
    unsigned char *code, *dispatcher, *trampoline;
    int           def_count;
    int           defs[24];
};

struct def_record
{
    unsigned char *site;
    int            len;            /* 5 or 6 */
    int            reg;
    unsigned char  saved[6];
    unsigned char *stub;
    struct hook_record *hook;
};

static struct hook_record hooks[MAX_HOOKS];
static int hook_count;
static struct def_record defs[MAX_DEFS];
static int def_count;
static const struct smcfix_host *host;

/* ---------------------------------------------------------------------- */
/* x86-32 instruction length decoder (no 64-bit forms).                    */

static int modrm_length(const unsigned char *p, int addr16)
{
    unsigned char modrm = p[0], mod = modrm >> 6, rm = modrm & 7;
    int len = 1;
    if (addr16)
    {
        if (mod == 0 && rm == 6) return len + 2;
        if (mod == 1) return len + 1;
        if (mod == 2) return len + 2;
        return len;
    }
    if (mod != 3 && rm == 4)
    {
        unsigned char sib = p[1];
        len++;
        if (mod == 0 && (sib & 7) == 5) len += 4;
    }
    if (mod == 0 && rm == 5) len += 4;
    else if (mod == 1) len += 1;
    else if (mod == 2) len += 4;
    return len;
}

/* Returns the instruction length, or 0 for anything not understood.
 * *rel_kind: 0 none, 1 rel8 branch, 4 rel32 branch/call (offset at *rel_offset). */
static int smcfix_insn_length(const unsigned char *code, int *rel_kind, int *rel_offset)
{
    const unsigned char *p = code;
    int opsize16 = 0, addr16 = 0, len;
    unsigned char op;

    *rel_kind = 0;
    *rel_offset = 0;
    for (;;)
    {
        op = *p;
        if (op == 0x66) opsize16 = 1;
        else if (op == 0x67) addr16 = 1;
        else if (op == 0xF0 || op == 0xF2 || op == 0xF3 || op == 0x2E || op == 0x36 ||
                 op == 0x3E || op == 0x26 || op == 0x64 || op == 0x65) ;
        else break;
        p++;
        if (p - code > 4) return 0;
    }
    op = *p++;
    int imm_z = opsize16 ? 2 : 4;

    if (op == 0x0F)
    {
        unsigned char op2 = *p++;
        if (op2 >= 0x80 && op2 <= 0x8F) { *rel_kind = 4; *rel_offset = p - code; return p - code + 4; }
        if ((op2 >= 0x40 && op2 <= 0x4F) || (op2 >= 0x90 && op2 <= 0x9F) || op2 == 0xAF ||
            op2 == 0xB6 || op2 == 0xB7 || op2 == 0xBE || op2 == 0xBF || op2 == 0xA3 || op2 == 0xAB ||
            op2 == 0xB3 || op2 == 0xBB || op2 == 0xBC || op2 == 0xBD || op2 == 0xA5 || op2 == 0xAD ||
            op2 == 0xB0 || op2 == 0xB1 || op2 == 0xC0 || op2 == 0xC1 ||
            (op2 >= 0x10 && op2 <= 0x17) || (op2 >= 0x28 && op2 <= 0x2F) ||
            (op2 >= 0x51 && op2 <= 0x7F && op2 != 0x77) || op2 == 0x1F || op2 == 0x18 ||
            (op2 >= 0xD1 && op2 <= 0xFE))
            return p - code + modrm_length(p, addr16);
        if (op2 == 0xA4 || op2 == 0xAC || op2 == 0xBA || op2 == 0x70 || op2 == 0x71 ||
            op2 == 0x72 || op2 == 0x73 || op2 == 0xC2 || op2 == 0xC4 || op2 == 0xC5 || op2 == 0xC6)
            return p - code + modrm_length(p, addr16) + 1;
        if (op2 == 0xA2 || op2 == 0x31 || (op2 >= 0xC8 && op2 <= 0xCF) || op2 == 0x77 ||
            op2 == 0xA0 || op2 == 0xA1 || op2 == 0xA8 || op2 == 0xA9)
            return p - code;
        return 0;
    }

    /* ALU r/m forms 00-3F (excluding prefixes/specials handled above). */
    if (op < 0x40 && (op & 7) < 4) return p - code + modrm_length(p, addr16);
    if (op < 0x40 && (op & 7) == 4) return p - code + 1;
    if (op < 0x40 && (op & 7) == 5) return p - code + imm_z;
    if (op < 0x40) return (op == 0x27 || op == 0x2F || op == 0x37 || op == 0x3F ||
                          op == 0x06 || op == 0x07 || op == 0x0E || op == 0x16 ||
                          op == 0x17 || op == 0x1E || op == 0x1F) ? p - code : 0;
    if (op >= 0x40 && op <= 0x61) return p - code;         /* inc/dec/push/pop/pusha/popa */
    if (op == 0x68) return p - code + imm_z;
    if (op == 0x6A) return p - code + 1;
    if (op == 0x69) return p - code + modrm_length(p, addr16) + imm_z;
    if (op == 0x6B) return p - code + modrm_length(p, addr16) + 1;
    if (op >= 0x70 && op <= 0x7F) { *rel_kind = 1; *rel_offset = p - code; return p - code + 1; }
    if (op == 0x80 || op == 0x82 || op == 0x83) return p - code + modrm_length(p, addr16) + 1;
    if (op == 0x81) return p - code + modrm_length(p, addr16) + imm_z;
    if (op >= 0x84 && op <= 0x8F) return p - code + modrm_length(p, addr16);
    if (op >= 0x90 && op <= 0x99) return p - code;
    if (op == 0x9B || op == 0x9C || op == 0x9D || op == 0x9E || op == 0x9F) return p - code;
    if (op >= 0xA0 && op <= 0xA3) return p - code + (addr16 ? 2 : 4);
    if (op >= 0xA4 && op <= 0xA7) return p - code;
    if (op == 0xA8) return p - code + 1;
    if (op == 0xA9) return p - code + imm_z;
    if (op >= 0xAA && op <= 0xAF) return p - code;
    if (op >= 0xB0 && op <= 0xB7) return p - code + 1;
    if (op >= 0xB8 && op <= 0xBF) return p - code + imm_z;
    if (op == 0xC0 || op == 0xC1 || op == 0xC6) return p - code + modrm_length(p, addr16) + 1;
    if (op == 0xC7) return p - code + modrm_length(p, addr16) + imm_z;
    if (op == 0xC2) return p - code + 2;
    if (op == 0xC3 || op == 0xC9 || op == 0xCC) return p - code;
    if (op == 0xC8) return p - code + 3;
    if (op >= 0xD0 && op <= 0xD3) return p - code + modrm_length(p, addr16);
    if (op >= 0xD8 && op <= 0xDF) return p - code + modrm_length(p, addr16);   /* x87 */
    if (op == 0xE8 || op == 0xE9) { *rel_kind = 4; *rel_offset = p - code; return p - code + 4; }
    if (op == 0xEB || (op >= 0xE0 && op <= 0xE3)) { *rel_kind = 1; *rel_offset = p - code; return p - code + 1; }
    if (op == 0xF6)
    {
        len = modrm_length(p, addr16);
        return p - code + len + (((p[0] >> 3) & 7) < 2 ? 1 : 0);
    }
    if (op == 0xF7)
    {
        len = modrm_length(p, addr16);
        return p - code + len + (((p[0] >> 3) & 7) < 2 ? imm_z : 0);
    }
    if (op == 0xF5 || op == 0xF8 || op == 0xF9 || op == 0xFA || op == 0xFB || op == 0xFC || op == 0xFD)
        return p - code;
    if (op == 0xFE || op == 0xFF) return p - code + modrm_length(p, addr16);
    return 0;
}


/* ---------------------------------------------------------------------- */
/* Helpers.                                                                */

static unsigned int rd32(const unsigned char *p)
{
    return p[0] | (p[1] << 8) | (p[2] << 16) | ((unsigned int)p[3] << 24);
}

static void wr32(unsigned char *p, unsigned int v)
{
    p[0] = v; p[1] = v >> 8; p[2] = v >> 16; p[3] = v >> 24;
}

static void emit_jmp(unsigned char *at, const void *target)
{
    at[0] = 0xE9;
    wr32(at + 1, (unsigned int)target - ((unsigned int)at + 5));
}

/* ---------------------------------------------------------------------- */
/* Matcher.                                                                */

enum { V_UNK, V_T, V_MEM32, V_MEM8 };
enum { SRC_IMM, SRC_PTR };

struct val { int kind; unsigned int addr; int def; };

struct local_def { unsigned char *site; int len, reg, store_use, call_use; };

struct match
{
    int src_kind;
    unsigned int src;
    unsigned int ob;
    unsigned char *end;
    int ndefs;
    struct local_def defs[8];
};

static int new_def(struct match *m, unsigned char *site, int len, int reg)
{
    if (m->ndefs == 8) return -1;
    m->defs[m->ndefs].site = site;
    m->defs[m->ndefs].len = len;
    m->defs[m->ndefs].reg = reg;
    m->defs[m->ndefs].store_use = 0;
    m->defs[m->ndefs].call_use = 0;
    return m->ndefs++;
}

/* Base register of a memory operand, -1 for an absolute address. Returns -2
 * for register-direct operands. */
static int mem_base(const unsigned char *modrm_byte)
{
    unsigned char modrm = modrm_byte[0], mod = modrm >> 6, rm = modrm & 7;
    if (mod == 3) return -2;
    if (rm == 4) return modrm_byte[1] & 7 /* SIB base */ ;
    if (mod == 0 && rm == 5) return -1;
    return rm;
}

/* A memory write is tolerated only to the stack, the frame or an absolute
 * address; a write through any other register might alias T. */
static int store_target_ok(const unsigned char *modrm_byte, const struct val *regs)
{
    int base = mem_base(modrm_byte);
    (void)regs;
    if (base == -1 || base == 4 || base == 5) return 1;
    return 0;
}

static int is_def_of_t(const unsigned char *p, int len, int *reg, int *src_kind, unsigned int *src)
{
    if (p[0] >= 0xB8 && p[0] <= 0xBF && len == 5)
    { *reg = p[0] - 0xB8; *src_kind = SRC_IMM; *src = rd32(p + 1); return 1; }
    if (p[0] == 0xA1 && len == 5)
    { *reg = 0; *src_kind = SRC_PTR; *src = rd32(p + 1); return 1; }
    if (p[0] == 0x8B && len == 6 && (p[1] & 0xC7) == 0x05)
    { *reg = (p[1] >> 3) & 7; *src_kind = SRC_PTR; *src = rd32(p + 2); return 1; }
    return 0;
}

static int match_template(unsigned char *start, unsigned char *end, struct match *m)
{
    struct val regs[8];
    unsigned char *p = start;
    int i, len, kind, off, reg, sk, d;
    unsigned int sv;
    int unhook32 = 0, unhook8 = 0, call_seen = 0, rehook32 = 0, rehook8 = 0;

    for (i = 0; i < 8; i++) { regs[i].kind = V_UNK; regs[i].addr = 0; regs[i].def = -1; }
    m->ndefs = 0;
    m->ob = 0;

    len = smcfix_insn_length(p, &kind, &off);
    if (!len || !is_def_of_t(p, len, &reg, &m->src_kind, &m->src)) return 0;
    if ((d = new_def(m, p, len, reg)) < 0) return 0;
    regs[reg].kind = V_T; regs[reg].def = d;
    p += len;

    for (i = 0; i < 48 && p < end - 16; i++)
    {
        unsigned char op = p[0];
        len = smcfix_insn_length(p, &kind, &off);
        if (!len) return 0;

        /* Another load of T (or of an unrelated immediate/memory word). */
        if (is_def_of_t(p, len, &reg, &sk, &sv))
        {
            if (sk == m->src_kind && sv == m->src)
            {
                if ((d = new_def(m, p, len, reg)) < 0) return 0;
                regs[reg].kind = V_T; regs[reg].def = d;
            }
            else if (sk == SRC_PTR) { regs[reg].kind = V_MEM32; regs[reg].addr = sv; }
            else regs[reg].kind = V_UNK;
            p += len;
            continue;
        }

        switch (op)
        {
        case 0x8B:                                    /* mov r32, r/m32 */
        {
            int dst = (p[1] >> 3) & 7, base = mem_base(p + 1);
            if (base == -2) regs[dst] = regs[p[1] & 7];
            else if ((p[1] >> 6) == 0 && base >= 0 && base != 4 && base != 5 && regs[base].kind == V_T)
            {   /* save dword */
                m->defs[regs[base].def].store_use = 1;
                regs[dst].kind = V_UNK;
            }
            else regs[dst].kind = V_UNK;
            break;
        }
        case 0x89:                                    /* mov r/m32, r32 */
        {
            int src = (p[1] >> 3) & 7, base = mem_base(p + 1);
            if (base == -2) { regs[p[1] & 7] = regs[src]; break; }
            if ((p[1] >> 6) == 0 && base >= 0 && base != 4 && base != 5 && regs[base].kind == V_T)
            {
                m->defs[regs[base].def].store_use = 1;
                if (!call_seen)
                {
                    if (regs[src].kind != V_MEM32 || (m->ob && m->ob != regs[src].addr)) return 0;
                    m->ob = regs[src].addr;
                    unhook32 = 1;
                }
                else rehook32 = 1;
                break;
            }
            if (!store_target_ok(p + 1, regs)) return 0;
            break;
        }
        case 0x8A:                                    /* mov r8, r/m8 */
        {
            int dst = (p[1] >> 3) & 7, base = mem_base(p + 1);
            if ((p[1] >> 6) == 1 && base >= 0 && base != 4 && regs[base].kind == V_T && p[2] == 4)
            {   /* save byte */
                m->defs[regs[base].def].store_use = 1;
                regs[dst & 3].kind = V_UNK;
            }
            else if ((p[1] & 0xC7) == 0x05 && dst < 4)
            { regs[dst].kind = V_MEM8; regs[dst].addr = rd32(p + 2); }
            else regs[dst & 3].kind = V_UNK;
            break;
        }
        case 0x88:                                    /* mov r/m8, r8 */
        {
            int src = (p[1] >> 3) & 7, base = mem_base(p + 1);
            if (base == -2) { regs[p[1] & 7 & 3].kind = V_UNK; break; }
            if ((p[1] >> 6) == 1 && base >= 0 && base != 4 && regs[base].kind == V_T && p[2] == 4)
            {
                m->defs[regs[base].def].store_use = 1;
                if (!call_seen)
                {
                    if (src >= 4 || regs[src].kind != V_MEM8 || !m->ob || regs[src].addr != m->ob + 4) return 0;
                    unhook8 = 1;
                }
                else rehook8 = 1;
                break;
            }
            if (!store_target_ok(p + 1, regs)) return 0;
            break;
        }
        case 0xA0:                                    /* mov al, [abs] */
            regs[0].kind = V_MEM8; regs[0].addr = rd32(p + 1);
            break;
        case 0x0F:
            if (p[1] == 0xB6 && (p[2] & 0xC7) == 0x05)  /* movzx r32, byte [abs] */
            { int dst = (p[2] >> 3) & 7; regs[dst].kind = V_MEM8; regs[dst].addr = rd32(p + 3); }
            else if (p[1] == 0xB6 || p[1] == 0xB7 || p[1] == 0xBE || p[1] == 0xBF)
                regs[(p[2] >> 3) & 7].kind = V_UNK;
            else if (p[1] == 0x1F) ;                  /* nop */
            else return 0;
            break;
        case 0x50: case 0x51: case 0x52: case 0x53: case 0x54: case 0x55: case 0x56: case 0x57:
        case 0x6A: case 0x68: case 0x90:
            break;
        case 0x58: case 0x59: case 0x5A: case 0x5B: case 0x5C: case 0x5D: case 0x5E: case 0x5F:
            regs[op - 0x58].kind = V_UNK;
            break;
        case 0xC6: case 0xC7:                         /* mov r/m, imm */
            if (mem_base(p + 1) == -2) regs[p[1] & 7].kind = V_UNK;
            else if (!store_target_ok(p + 1, regs)) return 0;
            break;
        case 0x83: case 0x81: case 0x80:
        {
            int sub = (p[1] >> 3) & 7, base = mem_base(p + 1);
            if (sub == 7) break;                      /* cmp */
            if (base == -2) regs[p[1] & 7].kind = V_UNK;
            else if (!store_target_ok(p + 1, regs)) return 0;
            break;
        }
        case 0x85: case 0x84: case 0x3B: case 0x39: case 0x3A: case 0x38: case 0x3D: case 0x3C: case 0xA8: case 0xA9:
            break;                                    /* test / cmp */
        case 0x8D:                                    /* lea */
            regs[(p[1] >> 3) & 7].kind = V_UNK;
            break;
        case 0x01: case 0x03: case 0x09: case 0x0B: case 0x21: case 0x23: case 0x29: case 0x2B:
        case 0x31: case 0x33: case 0x11: case 0x13: case 0x19: case 0x1B:
            if (mem_base(p + 1) == -2) { regs[p[1] & 7].kind = V_UNK; regs[(p[1] >> 3) & 7].kind = V_UNK; }
            else if (!(op & 2) && !store_target_ok(p + 1, regs)) return 0;
            else regs[(p[1] >> 3) & 7].kind = V_UNK;
            break;
        case 0xE8:                                    /* call rel32 */
            if (!(unhook32 && unhook8)) return 0;
            call_seen = 1;
            regs[0].kind = regs[1].kind = regs[2].kind = V_UNK;
            break;
        case 0xFF:
        {
            int sub = (p[1] >> 3) & 7;
            if (sub == 6) break;                      /* push r/m */
            if (sub == 2)
            {
                if (!(unhook32 && unhook8)) return 0;
                if ((p[1] >> 6) == 3 && regs[p[1] & 7].kind == V_T)
                    m->defs[regs[p[1] & 7].def].call_use = 1;
                call_seen = 1;
                regs[0].kind = regs[1].kind = regs[2].kind = V_UNK;
                break;
            }
            return 0;                                 /* jmp / inc / dec / far forms */
        }
        default:
            return 0;                                 /* anything unexpected: not this template */
        }
        p += len;
        if (rehook32 && rehook8) break;
    }
    if (!(unhook32 && unhook8 && call_seen && rehook32 && rehook8)) return 0;
    m->end = p;
    {
        int stores = 0;
        for (i = 0; i < m->ndefs; i++)
        {
            if (m->defs[i].store_use && m->defs[i].call_use) return 0;
            stores += m->defs[i].store_use;
        }
        if (!stores) return 0;
    }
    return 1;
}

/* ---------------------------------------------------------------------- */
/* Trampoline, dispatcher, stubs.                                          */

/* The original bytes (from OB, then T) up to an instruction boundary at or
 * past 5, relocated, then a jump back into T. */
static int build_trampoline(const unsigned char *orig, unsigned char *t, unsigned char *out)
{
    unsigned char buf[32];
    int i, pos = 0, len, kind, off;

    for (i = 0; i < 5; i++) buf[i] = orig[i];
    for (i = 5; i < 32; i++) buf[i] = t[i];
    while (pos < 5)
    {
        len = smcfix_insn_length(buf + pos, &kind, &off);
        if (!len || pos + len > 24) return 0;
        if (kind == 1) return 0;                          /* short branch in the prologue */
        if (buf[pos] == 0xC3 || buf[pos] == 0xC2) return 0;
        for (i = 0; i < len; i++) out[pos + i] = buf[pos + i];
        if (kind == 4)
        {
            unsigned int target = (unsigned int)t + pos + len + rd32(buf + pos + off);
            wr32(out + pos + off, target - ((unsigned int)out + pos + len));
        }
        pos += len;
    }
    emit_jmp(out + pos, t + pos);
    return 1;
}

#define HOOK_CODE_SIZE 2048
#define DISPATCHER_OFF 0
#define TRAMPOLINE_OFF 48
#define STUBS_OFF      96
#define STUB_SIZE      48

static void emit_dispatcher(struct hook_record *r)
{
    unsigned char *c = r->dispatcher;
    unsigned int shadow = (unsigned int)r->shadow, ob = r->ob;

    /*  push eax
     *  mov  eax, [D]   ; cmp eax, [OB]   ; jne hook
     *  mov  al, [D+4]  ; cmp al, [OB+4]  ; jne hook
     *  pop  eax ; jmp trampoline
     * hook:
     *  pop  eax ; jmp [hook_slot] */
    c[0] = 0x50;
    c[1] = 0xA1; wr32(c + 2, shadow);
    c[6] = 0x3B; c[7] = 0x05; wr32(c + 8, ob);
    c[12] = 0x75; c[13] = 33 - 14;
    c[14] = 0xA0; wr32(c + 15, shadow + 4);
    c[19] = 0x3A; c[20] = 0x05; wr32(c + 21, ob + 4);
    c[25] = 0x75; c[26] = 33 - 27;
    c[27] = 0x58;
    emit_jmp(c + 28, r->trampoline);
    c[33] = 0x58;
    c[34] = 0xFF; c[35] = 0x25; wr32(c + 36, (unsigned int)&r->hook_slot);
}

static void __stdcall smcfix_setup(struct hook_record *r);

/* Stub for one patched load (site, len L, register R):
 *     pushfd ; pushad ; push r ; call smcfix_setup ; popad
 *     add  dword [esp+4], L-5          ; return past the whole original instruction
 *     cmp  dword [state], 1 ; jne fallback
 *     popfd ; mov R, D ; ret
 * fallback:
 *     popfd ; <original instruction> ; ret
 * Flags are those of the caller throughout. */
static void emit_def_stub(struct def_record *def)
{
    struct hook_record *r = def->hook;
    unsigned char *c = def->stub, *fallback_jump;
    int n = 0, i;

    c[n++] = 0x9C; c[n++] = 0x60;
    c[n++] = 0x68; wr32(c + n, (unsigned int)r); n += 4;
    c[n++] = 0xE8; wr32(c + n, (unsigned int)smcfix_setup - ((unsigned int)c + n + 4)); n += 4;
    c[n++] = 0x61;
    c[n++] = 0x83; c[n++] = 0x44; c[n++] = 0x24; c[n++] = 0x04; c[n++] = (unsigned char)(def->len - 5);
    c[n++] = 0x83; c[n++] = 0x3D; wr32(c + n, (unsigned int)&r->state); n += 4; c[n++] = 0x01;
    c[n++] = 0x75; fallback_jump = c + n++;
    c[n++] = 0x9D;
    c[n++] = 0xB8 + def->reg; wr32(c + n, (unsigned int)r->shadow); n += 4;
    c[n++] = 0xC3;
    *fallback_jump = (unsigned char)(c + n - (fallback_jump + 1));
    c[n++] = 0x9D;
    for (i = 0; i < def->len; i++) c[n++] = def->saved[i];
    c[n++] = 0xC3;
}

static void rewrite_defs(struct hook_record *r, int converted)
{
    int i;
    for (i = 0; i < r->def_count; i++)
    {
        struct def_record *def = &defs[r->defs[i]];
        unsigned char code[6];
        if (converted)
        {
            code[0] = 0xB8 + def->reg; wr32(code + 1, (unsigned int)r->shadow); code[5] = 0x90;
            host->write_code(def->site, code, def->len);
        }
        else host->write_code(def->site, def->saved, def->len);
    }
}

static void __stdcall smcfix_setup(struct hook_record *r)
{
    unsigned char *t, jmp[5];
    unsigned int hook;
    int i;

    if (r->state) return;
    while (__sync_lock_test_and_set(&r->lock, 1)) ;
    if (r->state) goto done;

    t = (unsigned char *)(r->t_ptr ? *(unsigned int *)r->t_ptr : r->t_imm);
    if (!t || t[0] != 0xE9) goto done;                /* not (currently) hooked: decide later */
    hook = (unsigned int)t + 5 + rd32(t + 1);

    if (r->h_ptr ? hook != *(unsigned int *)r->h_ptr
                 : (r->site_hint < hook || r->site_hint - hook >= 0x4000))
    {
        host->log("smcfix: refuse %08x: %08x jumps to %08x, not this hook (site %08x)\n",
                  r->ob, (unsigned int)t, hook, r->site_hint);
        goto refuse;
    }
    for (i = 0; i < hook_count; i++)
        if (&hooks[i] != r && hooks[i].state == 1 && hooks[i].target == (unsigned int)t)
        {
            host->log("smcfix: refuse %08x: %08x already converted\n", r->ob, (unsigned int)t);
            goto refuse;
        }
    if (!build_trampoline((const unsigned char *)r->ob, t, r->trampoline))
    {
        host->log("smcfix: refuse %08x: prologue of %08x not relocatable\n", r->ob, (unsigned int)t);
        goto refuse;
    }
    r->target = (unsigned int)t;
    r->hook_slot = hook;
    host->flush(r->code, HOOK_CODE_SIZE);
    jmp[0] = 0xE9;
    wr32(jmp + 1, (unsigned int)r->dispatcher - ((unsigned int)t + 5));
    host->write_code(t, jmp, 5);
    rewrite_defs(r, 1);
    r->state = 1;
    host->log("smcfix: ready %08x target %08x hook %08x (%d loads)\n", r->ob, (unsigned int)t, hook, r->def_count);
    goto done;
refuse:
    rewrite_defs(r, 0);
    r->state = 2;
done:
    __sync_lock_release(&r->lock);
}

/* ---------------------------------------------------------------------- */
/* Patching.                                                               */

static struct hook_record *hook_for(const struct match *m, unsigned char *first_site)
{
    struct hook_record *r;
    int i;
    for (i = 0; i < hook_count; i++)
        if (hooks[i].ob == m->ob)
        {
            r = &hooks[i];
            if ((m->src_kind == SRC_IMM ? r->t_imm : r->t_ptr) != m->src) return 0;  /* inconsistent */
            return r;
        }
    if (hook_count == MAX_HOOKS) return 0;
    r = &hooks[hook_count];
    r->code = host->alloc_code(HOOK_CODE_SIZE);
    if (!r->code) return 0;
    hook_count++;
    r->ob = m->ob;
    if (m->src_kind == SRC_IMM) r->t_imm = m->src;
    else r->t_ptr = m->src;
    r->h_ptr = (m->src_kind == SRC_PTR && m->src == m->ob + 8) ? m->ob + 12 : 0;
    r->site_hint = (unsigned int)first_site;
    r->dispatcher = r->code + DISPATCHER_OFF;
    r->trampoline = r->code + TRAMPOLINE_OFF;
    emit_dispatcher(r);
    return r;
}

static int smcfix_patch_range(unsigned char *start, unsigned char *end)
{
    unsigned char *p, call[6];
    struct match m;
    struct hook_record *r;
    int found = 0, i, needed;

    for (p = start; p < end - 64; p++)
    {
        unsigned char op = p[0];
        if (!((op >= 0xB8 && op <= 0xBF) || op == 0xA1 || (op == 0x8B && (p[1] & 0xC7) == 0x05))) continue;
        if (!match_template(p, end, &m)) continue;
        if (!(r = hook_for(&m, m.defs[0].site))) continue;

        needed = 0;
        for (i = 0; i < m.ndefs; i++) needed += m.defs[i].store_use;
        if (def_count + needed > MAX_DEFS || r->def_count + needed > 24 ||
            STUBS_OFF + (r->def_count + needed) * STUB_SIZE > HOOK_CODE_SIZE) break;

        for (i = 0; i < m.ndefs; i++)
        {
            struct def_record *def;
            int j;
            if (!m.defs[i].store_use) continue;
            def = &defs[def_count];
            def->site = m.defs[i].site;
            def->len = m.defs[i].len;
            def->reg = m.defs[i].reg;
            def->hook = r;
            for (j = 0; j < def->len; j++) def->saved[j] = def->site[j];
            def->stub = r->code + STUBS_OFF + r->def_count * STUB_SIZE;
            emit_def_stub(def);
            r->defs[r->def_count++] = def_count++;

            call[0] = 0xE8; wr32(call + 1, (unsigned int)def->stub - ((unsigned int)def->site + 5));
            call[5] = 0x90;
            host->write_code(def->site, call, def->len);
        }
        host->flush(r->code, HOOK_CODE_SIZE);
        found++;
        p = m.end - 1;
    }
    return found;
}

static void smcfix_init(const struct smcfix_host *h)
{
    host = h;
}

/* ---------------------------------------------------------------------- */
/* ntdll host.                                                             */

static void ntdll_log( const char *format, ... )
{
    char buffer[256];
    va_list args;

    va_start( args, format );
    _vsnprintf( buffer, sizeof(buffer) - 1, format, args );
    va_end( args );
    buffer[sizeof(buffer) - 1] = 0;
    TRACE( "%s", buffer );
}

static unsigned char *ntdll_alloc_code( unsigned int size )
{
    void *address = NULL;
    SIZE_T length = size;

    if (NtAllocateVirtualMemory( NtCurrentProcess(), &address, 0, &length,
                                 MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE ))
        return NULL;
    return address;
}

static void ntdll_flush( const void *address, unsigned int size )
{
    NtFlushInstructionCache( NtCurrentProcess(), address, size );
}

static void ntdll_write_code( void *dst, const void *src, unsigned int size )
{
    void *base = dst;
    SIZE_T length = size;
    ULONG old;
    unsigned int i;

    if (NtProtectVirtualMemory( NtCurrentProcess(), &base, &length, PAGE_EXECUTE_READWRITE, &old ))
        return;
    for (i = 0; i < size; i++) ((unsigned char *)dst)[i] = ((const unsigned char *)src)[i];
    NtProtectVirtualMemory( NtCurrentProcess(), &base, &length, old, &old );
    ntdll_flush( dst, size );
}

static const struct smcfix_host ntdll_host =
{
    ntdll_log, ntdll_alloc_code, ntdll_write_code, ntdll_flush
};

/***********************************************************************
 *           smcfix_scan_module
 *
 * Called with the loader lock held, after relocation and before any of the
 * module's code runs.
 */
void smcfix_scan_module( void *module, const IMAGE_NT_HEADERS *nt )
{
    const IMAGE_SECTION_HEADER *section = IMAGE_FIRST_SECTION( nt );
    unsigned char *base = module;
    int i, total = 0;

    smcfix_init( &ntdll_host );
    for (i = 0; i < nt->FileHeader.NumberOfSections; i++, section++)
    {
        unsigned char *start;
        if (!(section->Characteristics & IMAGE_SCN_MEM_EXECUTE)) continue;
        start = base + section->VirtualAddress;
        total += smcfix_patch_range( start, start + section->Misc.VirtualSize );
    }
    if (total) TRACE( "%p: %d FunctionHook::Original() sites converted\n", module, total );
}

#endif  /* __i386__ */
