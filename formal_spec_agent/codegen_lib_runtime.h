/* Freestanding-friendly zero-copy runtime primitives for c99-lib-v1 generated libraries. */
#ifndef FSA_LIB_RUNTIME_H
#define FSA_LIB_RUNTIME_H

#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#define FSA_SEQ_MOD INT64_C(4294967296)
#define FSA_SEQ_HALF INT64_C(2147483648)

enum fsa_kind {
    FSA_KIND_INT = 0,
    FSA_KIND_BOOL = 1,
    FSA_KIND_SEQ32 = 2,
    FSA_KIND_BYTES = 3,
    FSA_KIND_STRING = 4
};

enum fsa_err {
    FSA_OK = 0,
    FSA_ERR_OVERFLOW = 1,
    FSA_ERR_BYTE_CAP = 2,
    FSA_ERR_ARENA_CAP = 3,
    FSA_ERR_STRING_DOMAIN = 4,
    FSA_ERR_UNCOVERED = 5,
    FSA_ERR_CONFLICT = 6,
    FSA_ERR_INVARIANT = 7,
    FSA_ERR_TIMER_DELAY = 8,
    FSA_ERR_NONMONOTONIC = 9,
    FSA_ERR_TIMER_STEPS = 10,
    FSA_ERR_INVALID_ARG = 11,
    FSA_ERR_TEXT_CAP = 12
};

typedef struct {
    const uint8_t *ptr;
    uint16_t len;
} fsa_slice_t;

typedef struct {
    uint8_t *buf;
    uint32_t used;
    uint32_t cap;
    uint8_t *hr_ptr;
    uint16_t hr_len;
    uint16_t hr_avail;
    uint8_t no_retain;
} fsa_arena_t;

#ifndef FSA_CONCAT_HEADROOM
#define FSA_CONCAT_HEADROOM 64U
#endif
#ifndef FSA_CONCAT_HEADROOM_MIN
#define FSA_CONCAT_HEADROOM_MIN 20U
#endif

typedef struct {
    uint32_t valid;
    int64_t *vals;
} fsa_guard_memo_t;

typedef struct {
    fsa_arena_t *arena;
    int *err;
    uint16_t byte_cap;
    fsa_guard_memo_t *memo;
} fsa_rt_ctx_t;

typedef struct {
    uint8_t kind;
    int64_t i64;
    fsa_slice_t bytes;
} fsa_val_t;

static inline fsa_val_t fsa_val_int(int64_t v) {
    fsa_val_t out;
    out.kind = FSA_KIND_INT;
    out.i64 = v;
    out.bytes.ptr = NULL;
    out.bytes.len = 0;
    return out;
}

static inline fsa_val_t fsa_val_bool(int v) {
    fsa_val_t out;
    out.kind = FSA_KIND_BOOL;
    out.i64 = v ? 1 : 0;
    out.bytes.ptr = NULL;
    out.bytes.len = 0;
    return out;
}

static inline fsa_val_t fsa_val_seq32(uint32_t v) {
    fsa_val_t out;
    out.kind = FSA_KIND_SEQ32;
    out.i64 = (int64_t)v;
    out.bytes.ptr = NULL;
    out.bytes.len = 0;
    return out;
}

static inline fsa_val_t fsa_val_bytes(const uint8_t *ptr, uint16_t len) {
    fsa_val_t out;
    out.kind = FSA_KIND_BYTES;
    out.i64 = 0;
    out.bytes.ptr = ptr;
    out.bytes.len = len;
    return out;
}

static inline fsa_val_t fsa_val_str(const char *utf8_ptr, uint16_t len) {
    fsa_val_t out;
    out.kind = FSA_KIND_STRING;
    out.i64 = -1;
    out.bytes.ptr = (const uint8_t *)utf8_ptr;
    out.bytes.len = len;
    return out;
}

static inline fsa_val_t fsa_val_str_id(int64_t id) {
    fsa_val_t out;
    out.kind = FSA_KIND_STRING;
    out.i64 = id;
    out.bytes.ptr = NULL;
    out.bytes.len = 0;
    return out;
}

static inline int64_t fsa_min(int64_t a, int64_t b) {
    return a < b ? a : b;
}

static inline int64_t fsa_sub_if_ge(int64_t x, int64_t c) {
    return x >= c ? x - c : x;
}

static inline int64_t fsa_seq_dist(int64_t a, int64_t b) {
    uint64_t ua = (uint64_t)a & UINT64_C(0xFFFFFFFF);
    uint64_t ub = (uint64_t)b & UINT64_C(0xFFFFFFFF);
    return (int64_t)((ub - ua) & UINT64_C(0xFFFFFFFF));
}

static inline int64_t fsa_seq_add(int64_t a, int64_t b) {
    return (int64_t)(uint32_t)((uint32_t)(uint64_t)a + (uint32_t)(uint64_t)b);
}

static inline int fsa_seq_lt(int64_t a, int64_t b) {
    int64_t d = fsa_seq_dist(a, b);
    return d > 0 && d < FSA_SEQ_HALF;
}

static inline int fsa_seq_le(int64_t a, int64_t b) {
    return fsa_seq_dist(a, b) < FSA_SEQ_HALF;
}

static inline int fsa_seq_comparable(int64_t a, int64_t b) {
    return fsa_seq_dist(a, b) != FSA_SEQ_HALF;
}

static inline fsa_slice_t fsa_slice_make(const uint8_t *ptr, uint16_t len) {
    fsa_slice_t s;
    s.ptr = ptr;
    s.len = len;
    return s;
}

static inline int64_t fsa_rt_len_cap(const fsa_rt_ctx_t *rt, int64_t total) {
    if (*rt->err) return 0;
    if (total > (int64_t)rt->byte_cap) {
        *rt->err = FSA_ERR_BYTE_CAP;
        return 0;
    }
    return total;
}

static inline fsa_arena_t fsa_arena_make(uint8_t *buf, uint32_t cap) {
    fsa_arena_t a;
    a.buf = buf;
    a.used = 0U;
    a.cap = cap;
    a.hr_ptr = NULL;
    a.hr_len = 0U;
    a.hr_avail = 0U;
    a.no_retain = 0U;
    return a;
}

static inline void fsa_arena_rewind(fsa_arena_t *arena, uint32_t to_used) {
    if (arena->hr_ptr != NULL &&
        (uintptr_t)arena->hr_ptr + (uintptr_t)arena->hr_len > (uintptr_t)arena->buf + (uintptr_t)to_used) {
        arena->hr_ptr = NULL;
        arena->hr_len = 0U;
        arena->hr_avail = 0U;
    }
    arena->used = to_used;
}

static inline fsa_slice_t fsa_pk8(uint8_t b[1], int64_t n) {
    b[0] = (uint8_t)((uint64_t)n & UINT64_C(0xFF));
    return fsa_slice_make(b, 1U);
}

static inline fsa_slice_t fsa_pk16(uint8_t b[2], int64_t n) {
    uint16_t v = (uint16_t)(uint64_t)n;
    b[0] = (uint8_t)(v >> 8);
    b[1] = (uint8_t)(v & 0xFFU);
    return fsa_slice_make(b, 2U);
}

static inline fsa_slice_t fsa_pk32(uint8_t b[4], int64_t n) {
    uint32_t v = (uint32_t)(uint64_t)n;
    b[0] = (uint8_t)(v >> 24);
    b[1] = (uint8_t)((v >> 16) & 0xFFU);
    b[2] = (uint8_t)((v >> 8) & 0xFFU);
    b[3] = (uint8_t)(v & 0xFFU);
    return fsa_slice_make(b, 4U);
}

static inline uint32_t fsa_add_carry32(uint32_t acc, uint32_t w) {
    uint32_t s = acc + w;
    return s + (uint32_t)(s < acc);
}

#ifdef FSA_RUNTIME_SHARED
#define FSA_RT_DECL extern
#else
#define FSA_RT_DECL static inline
#endif

FSA_RT_DECL int64_t fsa_add(int64_t a, int64_t b, int *err);
FSA_RT_DECL int64_t fsa_sub(int64_t a, int64_t b, int *err);
FSA_RT_DECL int64_t fsa_mul(int64_t a, int64_t b, int *err);
FSA_RT_DECL uint8_t *fsa_arena_alloc(fsa_arena_t *arena, size_t n, int *err);
FSA_RT_DECL fsa_slice_t fsa_arena_copy(fsa_arena_t *arena, fsa_slice_t s, uint16_t byte_cap, int *err);
FSA_RT_DECL fsa_slice_t fsa_slice_sub(fsa_slice_t a, int64_t offset, int64_t count, uint16_t byte_cap, int *err);
FSA_RT_DECL int64_t fsa_slice_at_or_zero(fsa_slice_t a, int64_t offset, uint16_t byte_cap, int *err);
FSA_RT_DECL int64_t fsa_read_u16be(fsa_slice_t a, int64_t offset, uint16_t byte_cap, int *err);
FSA_RT_DECL int64_t fsa_read_u32be(fsa_slice_t a, int64_t offset, uint16_t byte_cap, int *err);
FSA_RT_DECL int fsa_slice_eq(fsa_slice_t a, fsa_slice_t b);
FSA_RT_DECL fsa_slice_t fsa_concat(fsa_arena_t *arena, fsa_slice_t a, fsa_slice_t b, uint16_t byte_cap, int *err);
FSA_RT_DECL fsa_slice_t fsa_concatv(fsa_arena_t *arena, const fsa_slice_t *parts, size_t n, uint16_t byte_cap, int *err);
FSA_RT_DECL fsa_slice_t fsa_concat3(fsa_arena_t *arena, fsa_slice_t a, fsa_slice_t b, fsa_slice_t c, uint16_t byte_cap, int *err);
FSA_RT_DECL fsa_slice_t fsa_concat4(fsa_arena_t *arena, fsa_slice_t a, fsa_slice_t b, fsa_slice_t c, fsa_slice_t d, uint16_t byte_cap, int *err);
FSA_RT_DECL fsa_slice_t fsa_pack8(fsa_arena_t *arena, int64_t n, uint16_t byte_cap, int *err);
FSA_RT_DECL fsa_slice_t fsa_pack16be(fsa_arena_t *arena, int64_t n, uint16_t byte_cap, int *err);
FSA_RT_DECL fsa_slice_t fsa_pack32be(fsa_arena_t *arena, int64_t n, uint16_t byte_cap, int *err);
FSA_RT_DECL int64_t fsa_checksum16(fsa_slice_t a, uint16_t byte_cap, int *err);
FSA_RT_DECL int64_t fsa_checksum16v(const fsa_slice_t *parts, size_t n, uint16_t byte_cap, int *err);
FSA_RT_DECL void fsa_buf_assign(uint8_t *dst, uint16_t *dst_len, uint16_t cap, fsa_slice_t src, int *err);
FSA_RT_DECL void fsa_zero_svars(int64_t *v, const uint8_t *idxs, size_t n);
FSA_RT_DECL int fsa_valid_utf8(const uint8_t *s, size_t n);
FSA_RT_DECL int fsa_norm_event_args(
    int event, int num_events, const uint8_t *ev_origin, const int *ev_nfields,
    const uint8_t *ev_kinds_flat, int kinds_stride,
    const fsa_val_t *args, int nargs, uint16_t byte_cap, fsa_val_t *ev_norm);
#ifndef FSA_RT_INLINE_OVF
#if (defined(__GNUC__) || defined(__clang__)) && !defined(FSA_RUNTIME_COMPACT_OVF)
#define FSA_RT_INLINE_OVF 1
#else
#define FSA_RT_INLINE_OVF 0
#endif
#endif
#ifndef FSA_RT_INLINE_MUL
#if FSA_RT_INLINE_OVF && \
    (defined(__LP64__) || defined(_WIN64) || (defined(__SIZEOF_POINTER__) && __SIZEOF_POINTER__ >= 8))
#define FSA_RT_INLINE_MUL 1
#else
#define FSA_RT_INLINE_MUL 0
#endif
#endif

#if FSA_RT_INLINE_OVF
FSA_RT_DECL int64_t fsa_rt_ovf_slow(const fsa_rt_ctx_t *rt);
static inline int64_t fsa_rt_add(const fsa_rt_ctx_t *rt, int64_t a, int64_t b) {
    int64_t out = 0;
    return __builtin_add_overflow(a, b, &out) ? fsa_rt_ovf_slow(rt) : out;
}
static inline int64_t fsa_rt_sub(const fsa_rt_ctx_t *rt, int64_t a, int64_t b) {
    int64_t out = 0;
    return __builtin_sub_overflow(a, b, &out) ? fsa_rt_ovf_slow(rt) : out;
}
#else
FSA_RT_DECL int64_t fsa_rt_add(const fsa_rt_ctx_t *rt, int64_t a, int64_t b);
FSA_RT_DECL int64_t fsa_rt_sub(const fsa_rt_ctx_t *rt, int64_t a, int64_t b);
#endif
#if FSA_RT_INLINE_MUL
static inline int64_t fsa_rt_mul(const fsa_rt_ctx_t *rt, int64_t a, int64_t b) {
    int64_t out = 0;
    return __builtin_mul_overflow(a, b, &out) ? fsa_rt_ovf_slow(rt) : out;
}
#else
FSA_RT_DECL int64_t fsa_rt_mul(const fsa_rt_ctx_t *rt, int64_t a, int64_t b);
#endif
#ifdef FSA_STRICT
#define fsa_rt_add_cert(rt, a, b) fsa_rt_add((rt), (a), (b))
#define fsa_rt_sub_cert(rt, a, b) fsa_rt_sub((rt), (a), (b))
#define fsa_rt_mul_cert(rt, a, b) fsa_rt_mul((rt), (a), (b))
#else
static inline int64_t fsa_rt_add_cert(const fsa_rt_ctx_t *rt, int64_t a, int64_t b) {
    (void)rt;
    return a + b;
}
static inline int64_t fsa_rt_sub_cert(const fsa_rt_ctx_t *rt, int64_t a, int64_t b) {
    (void)rt;
    return a - b;
}
static inline int64_t fsa_rt_mul_cert(const fsa_rt_ctx_t *rt, int64_t a, int64_t b) {
    (void)rt;
    return a * b;
}
#endif
FSA_RT_DECL fsa_slice_t fsa_rt_slice(const fsa_rt_ctx_t *rt, fsa_slice_t a, int64_t offset, int64_t count);
FSA_RT_DECL int64_t fsa_rt_at(const fsa_rt_ctx_t *rt, fsa_slice_t a, int64_t offset);
FSA_RT_DECL int64_t fsa_rt_u16be(const fsa_rt_ctx_t *rt, fsa_slice_t a, int64_t offset);
FSA_RT_DECL int64_t fsa_rt_u32be(const fsa_rt_ctx_t *rt, fsa_slice_t a, int64_t offset);
FSA_RT_DECL fsa_slice_t fsa_rt_cat(const fsa_rt_ctx_t *rt, fsa_slice_t a, fsa_slice_t b);
FSA_RT_DECL fsa_slice_t fsa_rt_cat3(const fsa_rt_ctx_t *rt, fsa_slice_t a, fsa_slice_t b, fsa_slice_t c);
FSA_RT_DECL fsa_slice_t fsa_rt_cat4(const fsa_rt_ctx_t *rt, fsa_slice_t a, fsa_slice_t b, fsa_slice_t c, fsa_slice_t d);
FSA_RT_DECL fsa_slice_t fsa_rt_catv(const fsa_rt_ctx_t *rt, const fsa_slice_t *parts, size_t n);
FSA_RT_DECL fsa_slice_t fsa_rt_p8(const fsa_rt_ctx_t *rt, int64_t n);
FSA_RT_DECL fsa_slice_t fsa_rt_p16(const fsa_rt_ctx_t *rt, int64_t n);
FSA_RT_DECL fsa_slice_t fsa_rt_p32(const fsa_rt_ctx_t *rt, int64_t n);
FSA_RT_DECL int64_t fsa_rt_csum(const fsa_rt_ctx_t *rt, fsa_slice_t a);
FSA_RT_DECL int64_t fsa_rt_csumv(const fsa_rt_ctx_t *rt, const fsa_slice_t *parts, size_t n);
FSA_RT_DECL void fsa_rt_assign(const fsa_rt_ctx_t *rt, uint8_t *dst, uint16_t *dst_len, uint16_t cap, fsa_slice_t src);
FSA_RT_DECL void fsa_rt_bvar_append(const fsa_rt_ctx_t *rt, uint8_t *dst, uint16_t *dst_len, uint16_t cap, fsa_slice_t rhs, uint16_t max_len);
FSA_RT_DECL void fsa_rt_pe_bytes(const fsa_rt_ctx_t *rt, fsa_val_t *dst, fsa_slice_t bs, int has_cb);

#if !defined(FSA_RUNTIME_SHARED) || defined(FSA_RUNTIME_IMPLEMENTATION)

#ifdef FSA_RUNTIME_SHARED
#define FSA_RT_DEF
#else
#define FSA_RT_DEF static inline
#endif

FSA_RT_DEF int64_t fsa_add(int64_t a, int64_t b, int *err) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        if (!*err) *err = FSA_ERR_OVERFLOW;
        return 0;
    }
    return a + b;
}

FSA_RT_DEF int64_t fsa_sub(int64_t a, int64_t b, int *err) {
    if ((b > 0 && a < INT64_MIN + b) || (b < 0 && a > INT64_MAX + b)) {
        if (!*err) *err = FSA_ERR_OVERFLOW;
        return 0;
    }
    return a - b;
}

FSA_RT_DEF int64_t fsa_mul(int64_t a, int64_t b, int *err) {
    if (a == 0 || b == 0) return 0;
    if (a == (int64_t)(int32_t)a && b == (int64_t)(int32_t)b) return a * b;
    if ((a == -1 && b == INT64_MIN) || (b == -1 && a == INT64_MIN)) {
        if (!*err) *err = FSA_ERR_OVERFLOW;
        return 0;
    }
    if ((a > 0 && b > 0 && a > INT64_MAX / b) ||
        (a > 0 && b < 0 && b < INT64_MIN / a) ||
        (a < 0 && b > 0 && a < INT64_MIN / b) ||
        (a < 0 && b < 0 && a < INT64_MAX / b)) {
        if (!*err) *err = FSA_ERR_OVERFLOW;
        return 0;
    }
    return a * b;
}

FSA_RT_DEF uint8_t *fsa_arena_alloc(fsa_arena_t *arena, size_t n, int *err) {
    if (n == 0) return arena ? arena->buf : NULL;
    if (!arena || !arena->buf || arena->used > arena->cap || n > (size_t)(arena->cap - arena->used)) {
        if (err && !*err) *err = FSA_ERR_ARENA_CAP;
        return NULL;
    }
    uint8_t *p = arena->buf + arena->used;
    arena->used += (uint32_t)n;
    return p;
}

FSA_RT_DEF fsa_slice_t fsa_arena_copy(fsa_arena_t *arena, fsa_slice_t s, uint16_t byte_cap, int *err) {
    fsa_slice_t empty = {NULL, 0};
    if (s.len > byte_cap) {
        if (err && !*err) *err = FSA_ERR_BYTE_CAP;
        return empty;
    }
    if (s.len == 0) return empty;
    uint8_t *p = fsa_arena_alloc(arena, s.len, err);
    if (!p) return empty;
    memcpy(p, s.ptr, s.len);
    return fsa_slice_make(p, s.len);
}

FSA_RT_DEF fsa_slice_t fsa_slice_sub(fsa_slice_t a, int64_t offset, int64_t count, uint16_t byte_cap, int *err) {
    fsa_slice_t empty = {NULL, 0};
    if (a.len > byte_cap) {
        if (err && !*err) *err = FSA_ERR_BYTE_CAP;
        return empty;
    }
    size_t start = offset < 0 ? 0U : ((uint64_t)offset > (uint64_t)a.len ? (size_t)a.len : (size_t)offset);
    size_t avail = (size_t)a.len - start;
    size_t n = count < 0 ? 0U : ((uint64_t)count > (uint64_t)avail ? avail : (size_t)count);
    return fsa_slice_make(n ? (a.ptr + start) : NULL, (uint16_t)n);
}

FSA_RT_DEF int64_t fsa_slice_at_or_zero(fsa_slice_t a, int64_t offset, uint16_t byte_cap, int *err) {
    if (a.len > byte_cap) {
        if (err && !*err) *err = FSA_ERR_BYTE_CAP;
        return 0;
    }
    if (offset < 0 || (uint64_t)offset >= (uint64_t)a.len) return 0;
    return (int64_t)a.ptr[(size_t)offset];
}

FSA_RT_DEF int64_t fsa_read_u16be(fsa_slice_t a, int64_t offset, uint16_t byte_cap, int *err) {
    int64_t b0 = fsa_slice_at_or_zero(a, offset, byte_cap, err);
    int64_t off1 = fsa_add(offset, INT64_C(1), err);
    int64_t b1 = fsa_slice_at_or_zero(a, off1, byte_cap, err);
    return (b0 << 8) | b1;
}

FSA_RT_DEF int64_t fsa_read_u32be(fsa_slice_t a, int64_t offset, uint16_t byte_cap, int *err) {
    return (fsa_read_u16be(a, offset, byte_cap, err) << 16) |
           fsa_read_u16be(a, fsa_add(offset, INT64_C(2), err), byte_cap, err);
}

FSA_RT_DEF int fsa_slice_eq(fsa_slice_t a, fsa_slice_t b) {
    if (a.len != b.len) return 0;
    if (a.len == 0) return 1;
    return memcmp(a.ptr, b.ptr, a.len) == 0;
}

FSA_RT_DEF fsa_slice_t fsa_concatv(fsa_arena_t *arena, const fsa_slice_t *parts, size_t n, uint16_t byte_cap, int *err) {
    fsa_slice_t empty = {NULL, 0};
    if (err && *err) return empty;
    size_t total = 0U;
    for (size_t i = 0U; i < n; i++) {
        if ((size_t)parts[i].len > (size_t)byte_cap - total) {
            if (err && !*err) *err = FSA_ERR_BYTE_CAP;
            return empty;
        }
        total += (size_t)parts[i].len;
    }
    if (total == 0U) return empty;
#ifndef FSA_STRICT
    {
        size_t last_idx = n;
        while (last_idx > 0U && parts[last_idx - 1U].len == 0U) {
            last_idx--;
        }
        if (last_idx >= 2U && arena && arena->buf && !arena->no_retain &&
            arena->hr_ptr != NULL && arena->used <= arena->cap) {
            fsa_slice_t last = parts[last_idx - 1U];
            size_t prefix_len = total - (size_t)last.len;
            if (last.ptr == (const uint8_t *)arena->hr_ptr &&
                last.len == arena->hr_len &&
                prefix_len > 0U &&
                prefix_len <= (size_t)arena->hr_avail &&
                (uintptr_t)arena->hr_ptr >= (uintptr_t)arena->buf + (uintptr_t)arena->hr_avail &&
                (uintptr_t)arena->hr_ptr + (uintptr_t)arena->hr_len <= (uintptr_t)arena->buf + (uintptr_t)arena->used) {
                uint8_t *dst = arena->hr_ptr - prefix_len;
                size_t off = 0U;
                for (size_t i = 0U; i + 1U < last_idx; i++) {
                    if (parts[i].len) {
                        memcpy(dst + off, parts[i].ptr, parts[i].len);
                        off += (size_t)parts[i].len;
                    }
                }
                arena->hr_ptr = dst;
                arena->hr_len = (uint16_t)total;
                arena->hr_avail = (uint16_t)(arena->hr_avail - (uint16_t)prefix_len);
                return fsa_slice_make(dst, (uint16_t)total);
            }
        }
        size_t hr = (arena && arena->buf && !arena->no_retain && arena->used <= arena->cap &&
                     total >= (size_t)FSA_CONCAT_HEADROOM_MIN &&
                     (size_t)(arena->cap - arena->used) >= total + (size_t)FSA_CONCAT_HEADROOM)
            ? (size_t)FSA_CONCAT_HEADROOM : 0U;
        uint8_t *raw = fsa_arena_alloc(arena, hr + total, err);
        if (!raw) return empty;
        uint8_t *p = raw + hr;
        size_t off = 0U;
        for (size_t i = 0U; i < n; i++) {
            if (parts[i].len) {
                memcpy(p + off, parts[i].ptr, parts[i].len);
                off += (size_t)parts[i].len;
            }
        }
        if (hr > 0U) {
            arena->hr_ptr = p;
            arena->hr_len = (uint16_t)total;
            arena->hr_avail = (uint16_t)hr;
        }
        return fsa_slice_make(p, (uint16_t)total);
    }
#else
    uint8_t *p = fsa_arena_alloc(arena, total, err);
    if (!p) return empty;
    size_t off = 0U;
    for (size_t i = 0U; i < n; i++) {
        if (parts[i].len) {
            memcpy(p + off, parts[i].ptr, parts[i].len);
            off += (size_t)parts[i].len;
        }
    }
    return fsa_slice_make(p, (uint16_t)total);
#endif
}

FSA_RT_DEF fsa_slice_t fsa_concat(fsa_arena_t *arena, fsa_slice_t a, fsa_slice_t b, uint16_t byte_cap, int *err) {
    fsa_slice_t parts[2] = { a, b };
    return fsa_concatv(arena, parts, 2U, byte_cap, err);
}

FSA_RT_DEF fsa_slice_t fsa_concat3(fsa_arena_t *arena, fsa_slice_t a, fsa_slice_t b, fsa_slice_t c, uint16_t byte_cap, int *err) {
    fsa_slice_t parts[3] = { a, b, c };
    return fsa_concatv(arena, parts, 3U, byte_cap, err);
}

FSA_RT_DEF fsa_slice_t fsa_concat4(fsa_arena_t *arena, fsa_slice_t a, fsa_slice_t b, fsa_slice_t c, fsa_slice_t d, uint16_t byte_cap, int *err) {
    fsa_slice_t parts[4] = { a, b, c, d };
    return fsa_concatv(arena, parts, 4U, byte_cap, err);
}

FSA_RT_DEF fsa_slice_t fsa_pack8(fsa_arena_t *arena, int64_t n, uint16_t byte_cap, int *err) {
    fsa_slice_t empty = {NULL, 0};
    if (byte_cap < 1) {
        if (err && !*err) *err = FSA_ERR_BYTE_CAP;
        return empty;
    }
    uint8_t *p = fsa_arena_alloc(arena, 1, err);
    if (!p) return empty;
    p[0] = (uint8_t)(n & 0xFF);
    return fsa_slice_make(p, 1);
}

FSA_RT_DEF fsa_slice_t fsa_pack16be(fsa_arena_t *arena, int64_t n, uint16_t byte_cap, int *err) {
    fsa_slice_t empty = {NULL, 0};
    if (byte_cap < 2) {
        if (err && !*err) *err = FSA_ERR_BYTE_CAP;
        return empty;
    }
    uint8_t *p = fsa_arena_alloc(arena, 2, err);
    if (!p) return empty;
    uint16_t v = (uint16_t)n;
    p[0] = (uint8_t)(v >> 8);
    p[1] = (uint8_t)(v & 0xFF);
    return fsa_slice_make(p, 2);
}

FSA_RT_DEF fsa_slice_t fsa_pack32be(fsa_arena_t *arena, int64_t n, uint16_t byte_cap, int *err) {
    fsa_slice_t empty = {NULL, 0};
    if (byte_cap < 4) {
        if (err && !*err) *err = FSA_ERR_BYTE_CAP;
        return empty;
    }
    uint8_t *p = fsa_arena_alloc(arena, 4, err);
    if (!p) return empty;
    uint32_t v = (uint32_t)n;
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)((v >> 16) & 0xFF);
    p[2] = (uint8_t)((v >> 8) & 0xFF);
    p[3] = (uint8_t)(v & 0xFF);
    return fsa_slice_make(p, 4);
}

FSA_RT_DEF int64_t fsa_checksum16(fsa_slice_t a, uint16_t byte_cap, int *err) {
    if (a.len > byte_cap) {
        if (err && !*err) *err = FSA_ERR_BYTE_CAP;
        return 0;
    }
    size_t i = 0;
    size_t alen = (size_t)a.len;
    const uint8_t *p = a.ptr;
    if (alen == 0U) return INT64_C(0xFFFF);
#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
    uint32_t acc = 0U;
    if ((((uintptr_t)p) & 1U) == 0U) {
        if (alen >= 2U && ((((uintptr_t)p) & 2U) != 0U)) {
            uint16_t h;
            memcpy(&h, p, 2U);
            acc = fsa_add_carry32(acc, (uint32_t)h);
            i = 2U;
        }
        for (; i + 16U <= alen; i += 16U) {
            uint32_t w0, w1, w2, w3;
#if defined(__GNUC__) || defined(__clang__)
            const uint8_t *q = (const uint8_t *)__builtin_assume_aligned(p + i, 4U);
#else
            const uint8_t *q = p + i;
#endif
            memcpy(&w0, q, 4U);
            memcpy(&w1, q + 4U, 4U);
            memcpy(&w2, q + 8U, 4U);
            memcpy(&w3, q + 12U, 4U);
            acc = fsa_add_carry32(acc, w0);
            acc = fsa_add_carry32(acc, w1);
            acc = fsa_add_carry32(acc, w2);
            acc = fsa_add_carry32(acc, w3);
        }
        for (; i + 4U <= alen; i += 4U) {
            uint32_t w;
#if defined(__GNUC__) || defined(__clang__)
            memcpy(&w, __builtin_assume_aligned(p + i, 4U), 4U);
#else
            memcpy(&w, p + i, 4U);
#endif
            acc = fsa_add_carry32(acc, w);
        }
        acc = (acc & UINT32_C(0xFFFF)) + (acc >> 16);
    }
    for (; i + 1U < alen; i += 2U) {
        acc += (uint32_t)p[i] | ((uint32_t)p[i + 1U] << 8);
    }
    if (i < alen) {
        acc += (uint32_t)p[i];
    }
    while (acc >> 16) {
        acc = (acc & UINT32_C(0xFFFF)) + (acc >> 16);
    }
    {
        uint32_t be = ((acc & UINT32_C(0xFF)) << 8) | ((acc >> 8) & UINT32_C(0xFF));
        return (int64_t)(UINT32_C(0xFFFF) - be);
    }
#else
    uint32_t acc = 0U;
    for (; i + 8U <= alen; i += 8U) {
        acc += (((uint32_t)p[i] << 8) | (uint32_t)p[i + 1U]) +
               (((uint32_t)p[i + 2U] << 8) | (uint32_t)p[i + 3U]) +
               (((uint32_t)p[i + 4U] << 8) | (uint32_t)p[i + 5U]) +
               (((uint32_t)p[i + 6U] << 8) | (uint32_t)p[i + 7U]);
    }
    for (; i + 1U < alen; i += 2U) {
        acc += ((uint32_t)p[i] << 8) | (uint32_t)p[i + 1U];
    }
    if (i < alen) {
        acc += ((uint32_t)p[i] << 8);
    }
    while (acc >> 16) {
        acc = (acc & UINT32_C(0xFFFF)) + (acc >> 16);
    }
    return (int64_t)(UINT32_C(0xFFFF) - acc);
#endif
}

FSA_RT_DEF int64_t fsa_checksum16v(const fsa_slice_t *parts, size_t n, uint16_t byte_cap, int *err) {
    if (err && *err) return 0;
    size_t total = 0U;
    for (size_t k = 0U; k < n; k++) {
        if ((size_t)parts[k].len > (size_t)byte_cap - total) {
            if (err && !*err) *err = FSA_ERR_BYTE_CAP;
            return 0;
        }
        total += (size_t)parts[k].len;
    }
#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
    uint32_t acc = 0U;
    int odd = 0;
    for (size_t k = 0U; k < n; k++) {
        size_t slen = (size_t)parts[k].len;
        if (slen == 0U) continue;
        const uint8_t *p = parts[k].ptr;
        size_t i = 0U;
        if (odd) {
            acc += ((uint32_t)p[0] << 8);
            odd = 0;
            i = 1U;
        }
        if ((((uintptr_t)(p + i)) & 1U) == 0U) {
            if (i + 2U <= slen && ((((uintptr_t)(p + i)) & 2U) != 0U)) {
                uint16_t h;
                memcpy(&h, p + i, 2U);
                acc = fsa_add_carry32(acc, (uint32_t)h);
                i += 2U;
            }
            for (; i + 16U <= slen; i += 16U) {
                uint32_t w0, w1, w2, w3;
#if defined(__GNUC__) || defined(__clang__)
                const uint8_t *q = (const uint8_t *)__builtin_assume_aligned(p + i, 4U);
#else
                const uint8_t *q = p + i;
#endif
                memcpy(&w0, q, 4U);
                memcpy(&w1, q + 4U, 4U);
                memcpy(&w2, q + 8U, 4U);
                memcpy(&w3, q + 12U, 4U);
                acc = fsa_add_carry32(acc, w0);
                acc = fsa_add_carry32(acc, w1);
                acc = fsa_add_carry32(acc, w2);
                acc = fsa_add_carry32(acc, w3);
            }
            for (; i + 4U <= slen; i += 4U) {
                uint32_t w;
#if defined(__GNUC__) || defined(__clang__)
                memcpy(&w, __builtin_assume_aligned(p + i, 4U), 4U);
#else
                memcpy(&w, p + i, 4U);
#endif
                acc = fsa_add_carry32(acc, w);
            }
            acc = (acc & UINT32_C(0xFFFF)) + (acc >> 16);
        }
        for (; i + 1U < slen; i += 2U) {
            acc += (uint32_t)p[i] | ((uint32_t)p[i + 1U] << 8);
        }
        if (i < slen) {
            acc += (uint32_t)p[i];
            odd = 1;
        }
    }
    while (acc >> 16) {
        acc = (acc & UINT32_C(0xFFFF)) + (acc >> 16);
    }
    {
        uint32_t be = ((acc & UINT32_C(0xFF)) << 8) | ((acc >> 8) & UINT32_C(0xFF));
        return (int64_t)(UINT32_C(0xFFFF) - be);
    }
#else
    uint32_t acc = 0U;
    int odd = 0;
    for (size_t k = 0U; k < n; k++) {
        size_t slen = (size_t)parts[k].len;
        if (slen == 0U) continue;
        const uint8_t *p = parts[k].ptr;
        size_t i = 0U;
        if (odd) {
            acc += (uint32_t)p[0];
            odd = 0;
            i = 1U;
        }
        for (; i + 8U <= slen; i += 8U) {
            acc += (((uint32_t)p[i] << 8) | (uint32_t)p[i + 1U]) +
                   (((uint32_t)p[i + 2U] << 8) | (uint32_t)p[i + 3U]) +
                   (((uint32_t)p[i + 4U] << 8) | (uint32_t)p[i + 5U]) +
                   (((uint32_t)p[i + 6U] << 8) | (uint32_t)p[i + 7U]);
        }
        for (; i + 1U < slen; i += 2U) {
            acc += ((uint32_t)p[i] << 8) | (uint32_t)p[i + 1U];
        }
        if (i < slen) {
            acc += ((uint32_t)p[i] << 8);
            odd = 1;
        }
    }
    while (acc >> 16) {
        acc = (acc & UINT32_C(0xFFFF)) + (acc >> 16);
    }
    return (int64_t)(UINT32_C(0xFFFF) - acc);
#endif
}

FSA_RT_DEF void fsa_buf_assign(uint8_t *dst, uint16_t *dst_len, uint16_t cap, fsa_slice_t src, int *err) {
    if (src.len > cap) {
        if (err && !*err) *err = FSA_ERR_BYTE_CAP;
        return;
    }
    if (src.len > 0 && !src.ptr) {
        if (err && !*err) *err = FSA_ERR_INVALID_ARG;
        return;
    }
    if (src.len) {
        memmove(dst, src.ptr, src.len);
    }
    *dst_len = src.len;
}

FSA_RT_DEF int fsa_valid_utf8(const uint8_t *s, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint8_t c = s[i];
        if (c < 0x80) { i++; continue; }
        int cont = 0;
        uint32_t cp = 0;
        if (c >= 0xC2 && c <= 0xDF) { cp = c & 0x1F; cont = 1; }
        else if (c >= 0xE0 && c <= 0xEF) { cp = c & 0x0F; cont = 2; }
        else if (c >= 0xF0 && c <= 0xF4) { cp = c & 0x07; cont = 3; }
        else return 0;
        if (i + (size_t)cont >= n) return 0;
        for (int j = 1; j <= cont; j++) {
            uint8_t cc = s[i + (size_t)j];
            if ((cc & 0xC0) != 0x80) return 0;
            cp = (cp << 6) | (cc & 0x3F);
        }
        if ((cont == 1 && cp < 0x80) ||
            (cont == 2 && cp < 0x800) ||
            (cont == 3 && cp < 0x10000) ||
            (cp >= 0xD800 && cp <= 0xDFFF) ||
            (cp > 0x10FFFF)) {
            return 0;
        }
        i += (size_t)cont + 1;
    }
    return 1;
}

FSA_RT_DEF int fsa_norm_event_args(
    int event, int num_events, const uint8_t *ev_origin, const int *ev_nfields,
    const uint8_t *ev_kinds_flat, int kinds_stride,
    const fsa_val_t *args, int nargs, uint16_t byte_cap, fsa_val_t *ev_norm) {
    if (event >= 0) {
        if (event >= num_events || ev_origin[event] || nargs != ev_nfields[event] || (nargs > 0 && !args)) {
            return FSA_ERR_INVALID_ARG;
        }
        const uint8_t *krow = ev_kinds_flat + (size_t)event * (size_t)kinds_stride;
        for (int i = 0; i < nargs; i++) {
            uint8_t k = krow[i];
            if (args[i].kind != k) return FSA_ERR_INVALID_ARG;
            ev_norm[i] = args[i];
            if (k == FSA_KIND_BYTES) {
                if (args[i].bytes.len > 0U && !args[i].bytes.ptr) return FSA_ERR_INVALID_ARG;
                if (args[i].bytes.len > byte_cap) return FSA_ERR_BYTE_CAP;
            } else if (k == FSA_KIND_BOOL) {
                if (args[i].i64 != 0 && args[i].i64 != 1) return FSA_ERR_INVALID_ARG;
            } else if (k == FSA_KIND_SEQ32) {
                if (args[i].i64 < 0 || args[i].i64 >= FSA_SEQ_MOD) return FSA_ERR_INVALID_ARG;
            } else if (k == FSA_KIND_STRING) {
                return FSA_ERR_STRING_DOMAIN;
            }
        }
    } else if (nargs != 0) {
        return FSA_ERR_INVALID_ARG;
    }
    return FSA_OK;
}

#if FSA_RT_INLINE_OVF
FSA_RT_DEF int64_t fsa_rt_ovf_slow(const fsa_rt_ctx_t *rt) {
    if (!*rt->err) *rt->err = FSA_ERR_OVERFLOW;
    return 0;
}
#else
FSA_RT_DEF int64_t fsa_rt_add(const fsa_rt_ctx_t *rt, int64_t a, int64_t b) {
    return fsa_add(a, b, rt->err);
}

FSA_RT_DEF int64_t fsa_rt_sub(const fsa_rt_ctx_t *rt, int64_t a, int64_t b) {
    return fsa_sub(a, b, rt->err);
}
#endif
#if !FSA_RT_INLINE_MUL
FSA_RT_DEF int64_t fsa_rt_mul(const fsa_rt_ctx_t *rt, int64_t a, int64_t b) {
    return fsa_mul(a, b, rt->err);
}
#endif

FSA_RT_DEF fsa_slice_t fsa_rt_slice(const fsa_rt_ctx_t *rt, fsa_slice_t a, int64_t offset, int64_t count) {
    return fsa_slice_sub(a, offset, count, rt->byte_cap, rt->err);
}

FSA_RT_DEF int64_t fsa_rt_at(const fsa_rt_ctx_t *rt, fsa_slice_t a, int64_t offset) {
    return fsa_slice_at_or_zero(a, offset, rt->byte_cap, rt->err);
}

FSA_RT_DEF int64_t fsa_rt_u16be(const fsa_rt_ctx_t *rt, fsa_slice_t a, int64_t offset) {
    return fsa_read_u16be(a, offset, rt->byte_cap, rt->err);
}

FSA_RT_DEF int64_t fsa_rt_u32be(const fsa_rt_ctx_t *rt, fsa_slice_t a, int64_t offset) {
    return fsa_read_u32be(a, offset, rt->byte_cap, rt->err);
}

FSA_RT_DEF fsa_slice_t fsa_rt_cat(const fsa_rt_ctx_t *rt, fsa_slice_t a, fsa_slice_t b) {
    return fsa_concat(rt->arena, a, b, rt->byte_cap, rt->err);
}

FSA_RT_DEF fsa_slice_t fsa_rt_cat3(const fsa_rt_ctx_t *rt, fsa_slice_t a, fsa_slice_t b, fsa_slice_t c) {
    return fsa_concat3(rt->arena, a, b, c, rt->byte_cap, rt->err);
}

FSA_RT_DEF fsa_slice_t fsa_rt_cat4(const fsa_rt_ctx_t *rt, fsa_slice_t a, fsa_slice_t b, fsa_slice_t c, fsa_slice_t d) {
    return fsa_concat4(rt->arena, a, b, c, d, rt->byte_cap, rt->err);
}

FSA_RT_DEF fsa_slice_t fsa_rt_catv(const fsa_rt_ctx_t *rt, const fsa_slice_t *parts, size_t n) {
    return fsa_concatv(rt->arena, parts, n, rt->byte_cap, rt->err);
}

FSA_RT_DEF fsa_slice_t fsa_rt_p8(const fsa_rt_ctx_t *rt, int64_t n) {
    return fsa_pack8(rt->arena, n, rt->byte_cap, rt->err);
}

FSA_RT_DEF fsa_slice_t fsa_rt_p16(const fsa_rt_ctx_t *rt, int64_t n) {
    return fsa_pack16be(rt->arena, n, rt->byte_cap, rt->err);
}

FSA_RT_DEF fsa_slice_t fsa_rt_p32(const fsa_rt_ctx_t *rt, int64_t n) {
    return fsa_pack32be(rt->arena, n, rt->byte_cap, rt->err);
}

FSA_RT_DEF int64_t fsa_rt_csum(const fsa_rt_ctx_t *rt, fsa_slice_t a) {
    return fsa_checksum16(a, rt->byte_cap, rt->err);
}

FSA_RT_DEF int64_t fsa_rt_csumv(const fsa_rt_ctx_t *rt, const fsa_slice_t *parts, size_t n) {
    return fsa_checksum16v(parts, n, rt->byte_cap, rt->err);
}

FSA_RT_DEF void fsa_rt_assign(const fsa_rt_ctx_t *rt, uint8_t *dst, uint16_t *dst_len, uint16_t cap, fsa_slice_t src) {
    fsa_buf_assign(dst, dst_len, cap, src, rt->err);
}

FSA_RT_DEF void fsa_rt_bvar_append(const fsa_rt_ctx_t *rt, uint8_t *dst, uint16_t *dst_len, uint16_t cap, fsa_slice_t rhs, uint16_t max_len) {
    if (*rt->err) return;
    uint16_t old_len = *dst_len;
    if ((size_t)old_len > (size_t)rt->byte_cap || (size_t)rhs.len > (size_t)rt->byte_cap - (size_t)old_len) {
        *rt->err = FSA_ERR_BYTE_CAP;
        return;
    }
    if (rhs.len > 0U && !rhs.ptr) {
        *rt->err = FSA_ERR_INVALID_ARG;
        return;
    }
    size_t sum = (size_t)old_len + (size_t)rhs.len;
    size_t take = sum <= (size_t)max_len ? sum : (size_t)max_len;
    if (take > (size_t)cap) {
        *rt->err = FSA_ERR_BYTE_CAP;
        return;
    }
    if (take > (size_t)old_len) {
        memmove(dst + old_len, rhs.ptr, take - (size_t)old_len);
    }
    *dst_len = (uint16_t)take;
}

FSA_RT_DEF void fsa_zero_svars(int64_t *v, const uint8_t *idxs, size_t n) {
    for (size_t i = 0U; i < n; i++) v[idxs[i]] = 0;
}

FSA_RT_DEF void fsa_rt_pe_bytes(const fsa_rt_ctx_t *rt, fsa_val_t *dst, fsa_slice_t bs, int has_cb) {
    if ((size_t)bs.len > (size_t)rt->byte_cap) {
        if (!*rt->err) *rt->err = FSA_ERR_BYTE_CAP;
    } else if (has_cb) {
        if (bs.len == 0U) {
            *dst = fsa_val_bytes(NULL, 0U);
        } else if (bs.ptr != NULL && rt->arena != NULL && rt->arena->buf != NULL &&
                   (uintptr_t)bs.ptr >= (uintptr_t)rt->arena->buf &&
                   (size_t)((uintptr_t)bs.ptr - (uintptr_t)rt->arena->buf) <= (size_t)rt->arena->used &&
                   (size_t)rt->arena->used - (size_t)((uintptr_t)bs.ptr - (uintptr_t)rt->arena->buf) >= (size_t)bs.len) {
            *dst = fsa_val_bytes(bs.ptr, bs.len);
        } else {
            *dst = fsa_val_bytes(NULL, 0U);
            dst->bytes = fsa_arena_copy(rt->arena, bs, rt->byte_cap, rt->err);
        }
    }
}

#endif /* !FSA_RUNTIME_SHARED || FSA_RUNTIME_IMPLEMENTATION */

#endif /* FSA_LIB_RUNTIME_H */
