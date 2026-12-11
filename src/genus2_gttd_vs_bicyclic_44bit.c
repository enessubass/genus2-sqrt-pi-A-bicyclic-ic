/*
 * Hakem-Zirhli Zirve Laboratuvari — Cephe 3:
 * 1) GTTD (2004/153, Math. Comp. 2007) Double-Large-Prime + Seyrek C11 Wiedemann mod r
 *    vs Sifir-Kucuk-Tabanli Lazy-Orbit Bicyclic Collapse (|F_small| = 0)
 *    vs Adil Montgomery Batch-Inversion mu_10-Pollard Rho (3-Yonlu Canli C11 Yarisi)
 * 2) Montgomery Batch-Inversion (B=32) + Barrett Reduction + mu_10-Inversiyonsuz 32B AoS DSU
 *    + Immutable-Edge Lock-Free Find & Per-Root Parallel Buffered Batch-Edge DSU (256-edge buffer + Prefetch)
 *    ile 8-Cekirdek 44-Bit & 46-Bit Rekoru
 *
 * Derleme:
 *   /usr/bin/clang -O3 -mcpu=apple-m1 -pthread -std=c11 -Wall -Wextra -lm \
 *     genus2_gttd_vs_bicyclic_44bit.c -o genus2_gttd_vs_bicyclic_44bit
 */

#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#endif
#define _POSIX_C_SOURCE 200809L

#include <inttypes.h>
#include <math.h>
#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif
#include <pthread.h>
#ifdef __APPLE__
#include <pthread/qos.h>
#endif
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define BATCH_B 64
#define EDGE_BATCH_CAP 256
#define MAX_PINS 65536
#define DP_STRIPES 64

/* =========================================================================
 * 1. Zamanlama, Saf C11 SHA-256 ve PRNG
 * ========================================================================= */

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static inline uint32_t rotr32(uint32_t x, int n) {
    return (x >> n) | (x << (32 - n));
}

static void sha256_bytes(const uint8_t *msg, size_t len, uint8_t out[32]) {
    static const uint32_t K[64] = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };
    uint32_t H[8] = {
        0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
        0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
    };
    size_t padded_len = ((len + 9 + 63) / 64) * 64;
    uint8_t *buf = (uint8_t *)calloc(padded_len, 1);
    memcpy(buf, msg, len);
    buf[len] = 0x80;
    uint64_t bit_len = (uint64_t)len * 8;
    for (int i = 0; i < 8; i++) buf[padded_len - 1 - i] = (uint8_t)(bit_len >> (8 * i));
    for (size_t off = 0; off < padded_len; off += 64) {
        uint32_t w[64];
        for (int i = 0; i < 16; i++) {
            w[i] = ((uint32_t)buf[off + 4*i] << 24) |
                   ((uint32_t)buf[off + 4*i + 1] << 16) |
                   ((uint32_t)buf[off + 4*i + 2] << 8) |
                   ((uint32_t)buf[off + 4*i + 3]);
        }
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=H[0], b=H[1], c=H[2], d=H[3], e=H[4], f=H[5], g=H[6], h=H[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = h + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            h = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        H[0]+=a; H[1]+=b; H[2]+=c; H[3]+=d; H[4]+=e; H[5]+=f; H[6]+=g; H[7]+=h;
    }
    free(buf);
    for (int i = 0; i < 8; i++) {
        out[4*i]   = (uint8_t)(H[i] >> 24);
        out[4*i+1] = (uint8_t)(H[i] >> 16);
        out[4*i+2] = (uint8_t)(H[i] >> 8);
        out[4*i+3] = (uint8_t)(H[i]);
    }
}

static uint64_t sha256_scalar(const char *tag, uint64_t mod) {
    uint8_t dig[32];
    sha256_bytes((const uint8_t *)tag, strlen(tag), dig);
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v = (v << 8) | dig[i];
    return 2 + (v % (mod - 3));
}

static inline uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    *s = x;
    return x * 2685821657736338717ULL;
}

/* =========================================================================
 * 2. Moduler Aritmetik (Barrett F_p + Hizli F_r)
 * ========================================================================= */

static inline uint32_t fp_add(uint32_t a, uint32_t b, uint32_t p) {
    uint32_t s = a + b; return s >= p ? s - p : s;
}
static inline uint32_t fp_sub(uint32_t a, uint32_t b, uint32_t p) {
    return a >= b ? a - b : a + p - b;
}
static inline uint32_t fp_neg(uint32_t a, uint32_t p) {
    return a == 0 ? 0 : p - a;
}
static inline uint32_t fp_mul(uint32_t a, uint32_t b, uint32_t p) {
    return (uint32_t)(((uint64_t)a * b) % p);
}
static inline uint32_t fp_mul_b(uint32_t a, uint32_t b, uint32_t p, uint64_t m) {
    uint64_t prod = (uint64_t)a * b;
    uint64_t q = (uint64_t)(((__uint128_t)prod * m) >> 64);
    uint64_t rem = prod - q * p;
    if (rem >= p) rem -= p;
    return (uint32_t)rem;
}
static inline uint32_t fp_mont_mul(uint32_t a, uint32_t b, uint32_t p, uint32_t p_inv_neg) {
    uint64_t t = (uint64_t)a * b;
    uint32_t m = (uint32_t)t * p_inv_neg;
    uint32_t u = (uint32_t)((t + (uint64_t)m * p) >> 32);
    return u >= p ? u - p : u;
}
static uint32_t compute_p_inv_neg32(uint32_t p) {
    uint32_t inv = 1u;
    for (int i = 0; i < 5; i++) inv *= 2u - p * inv;
    return 0u - inv;
}
static uint32_t fp_pow_b(uint32_t a, uint64_t e, uint32_t p, uint64_t m) {
    uint32_t res = 1, base = a;
    while (e > 0) {
        if (e & 1u) res = fp_mul_b(res, base, p, m);
        base = fp_mul_b(base, base, p, m);
        e >>= 1;
    }
    return res;
}
static inline uint32_t fp_inv(uint32_t a, uint32_t p) {
    int64_t t = 0, newt = 1, r = (int64_t)p, newr = (int64_t)a;
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += (int64_t)p;
    return (uint32_t)t;
}

static inline uint64_t fr_add(uint64_t a, uint64_t b, uint64_t r) {
    uint64_t s = a + b; return s >= r ? s - r : s;
}
static inline uint64_t fr_sub(uint64_t a, uint64_t b, uint64_t r) {
    return a >= b ? a - b : a + r - b;
}
static inline uint64_t fr_neg(uint64_t a, uint64_t r) {
    return a == 0 ? 0 : r - a;
}
static inline uint64_t fr_mul_fast(uint64_t a, uint64_t b, uint64_t r, double inv_r) {
    if (__builtin_expect(r < (1ULL << 50), 1)) {
        uint64_t q = (uint64_t)((double)a * (double)b * inv_r);
        int64_t rem = (int64_t)((uint64_t)(a * b) - (uint64_t)(q * r));
        if (rem < 0) rem += (int64_t)r;
        if ((uint64_t)rem >= r) rem -= (int64_t)r;
        return (uint64_t)rem;
    }
    return (uint64_t)(((__uint128_t)a * b) % r);
}
static inline uint64_t fr_mul(uint64_t a, uint64_t b, uint64_t r) {
    return fr_mul_fast(a, b, r, 1.0 / (double)r);
}
static uint64_t fr_pow(uint64_t a, uint64_t e, uint64_t r) {
    __uint128_t res = 1, base = a % r;
    while (e > 0) {
        if (e & 1u) res = (res * base) % r;
        base = (base * base) % r;
        e >>= 1;
    }
    return (uint64_t)res;
}
static inline uint64_t fr_inv(uint64_t a, uint64_t r) {
    int64_t t = 0, newt = 1, rem = (int64_t)r, newr = (int64_t)a;
    while (newr != 0) {
        int64_t q = rem / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = rem - q * newr; rem = newr; newr = tmp;
    }
    if (t < 0) t += (int64_t)r;
    return (uint64_t)t;
}

/* =========================================================================
 * 3. mu_10 Egri Parametreleri + Grup Kapali Tablolar (Sifir DSU fr_inv!)
 * ========================================================================= */

typedef struct {
    int target_bits;
    uint32_t p;
    uint64_t p_barrett;
    uint32_t p_inv_neg32;
    uint32_t mont_R1;
    uint32_t mont_R2;
    uint32_t b;
    uint64_t r;
    double   inv_r_dbl;
    uint32_t inv2;
    uint32_t exp_3mod4;
    uint32_t zeta_pow[5];
    uint64_t mu_pow[5];
    uint64_t mu_signed[10];
    uint8_t  mu_mul[10][10];
    uint8_t  mu_inv[10];
    uint8_t  mu_neg[10];
} CurveParams;

static uint32_t find_primitive_root(uint32_t p, uint64_t m) {
    uint32_t phi = p - 1, facs[32], t = phi; int nf = 0;
    for (uint32_t d = 2; d * d <= t; d++) {
        if (t % d == 0) { facs[nf++] = d; while (t % d == 0) t /= d; }
    }
    if (t > 1) facs[nf++] = t;
    for (uint32_t g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) if (fp_pow_b(g, phi / facs[i], p, m) == 1) { ok = 0; break; }
        if (ok) return g;
    }
    return 0;
}

static CurveParams init_mu10_curve(int bits, uint32_t p, uint32_t b, uint64_t r) {
    CurveParams cp; memset(&cp, 0, sizeof(cp));
    cp.target_bits = bits; cp.p = p;
    cp.p_barrett = (uint64_t)((((__uint128_t)1 << 64)) / p);
    cp.p_inv_neg32 = compute_p_inv_neg32(p);
    cp.mont_R1 = (uint32_t)((1ULL << 32) % p);
    cp.mont_R2 = (uint32_t)((((__uint128_t)1 << 64)) % p);
    cp.b = b; cp.r = r;
    cp.inv_r_dbl = 1.0 / (double)r;
    cp.inv2 = (p + 1u) >> 1;
    cp.exp_3mod4 = (p + 1u) >> 2;
    uint32_t g = find_primitive_root(p, cp.p_barrett);
    uint32_t zeta = fp_pow_b(g, (p - 1u) / 5u, p, cp.p_barrett);
    cp.zeta_pow[0] = 1;
    for (int i = 1; i < 5; i++) cp.zeta_pow[i] = fp_mul_b(cp.zeta_pow[i - 1], zeta, p, cp.p_barrett);
    for (int a = 0; a < 10; a++) {
        int sa = a / 5, ea = a % 5;
        cp.mu_neg[a] = (uint8_t)((1 - sa) * 5 + ea);
        cp.mu_inv[a] = (uint8_t)(sa * 5 + ((5 - ea) % 5));
        for (int c = 0; c < 10; c++) {
            int sc = c / 5, ec = c % 5;
            cp.mu_mul[a][c] = (uint8_t)(((sa ^ sc) * 5) + ((ea + ec) % 5));
        }
    }
    return cp;
}

static inline uint32_t eval_f(const CurveParams *cp, uint32_t x) {
    uint32_t p = cp->p; uint64_t m = cp->p_barrett;
    uint32_t x2 = fp_mul_b(x, x, p, m), x4 = fp_mul_b(x2, x2, p, m);
    return fp_add(fp_mul_b(x4, x, p, m), cp->b, p);
}

/* =========================================================================
 * 4. Cins-2 Cantor Aritmetigi + Montgomery Batch-Inversion (B = 32)
 * ========================================================================= */

typedef struct { int deg; uint32_t u1, u0, v1, v0; } Div;

static inline Div div_zero(void) { return (Div){0, 0, 0, 0, 0}; }
static inline int div_eq(Div a, Div b) {
    return a.deg == b.deg && a.u1 == b.u1 && a.u0 == b.u0 && a.v1 == b.v1 && a.v0 == b.v0;
}
static inline Div div_sigma(Div a, const CurveParams *cp) {
    if (a.deg == 0) return a;
    uint32_t p = cp->p; uint64_t m = cp->p_barrett;
    Div res = a;
    if (a.deg == 2) {
        res.u1 = fp_mul_b(a.u1, cp->zeta_pow[1], p, m);
        res.u0 = fp_mul_b(a.u0, cp->zeta_pow[2], p, m);
        res.v1 = fp_mul_b(a.v1, cp->zeta_pow[4], p, m);
    } else if (a.deg == 1) {
        res.u0 = fp_mul_b(a.u0, cp->zeta_pow[1], p, m);
    }
    return res;
}

typedef struct { int deg; uint32_t c[14]; } Poly;
static void poly_trim(Poly *a) { while (a->deg >= 0 && a->c[a->deg] == 0) a->deg--; }
static Poly poly_zero(void) { Poly r; r.deg = -1; memset(r.c, 0, sizeof(r.c)); return r; }
static Poly poly_from_f(const CurveParams *cp) { Poly f = poly_zero(); f.deg = 5; f.c[5] = 1; f.c[0] = cp->b; return f; }
static Poly poly_from_div_u(Div d) {
    Poly r = poly_zero();
    if (d.deg == 0) { r.deg = 0; r.c[0] = 1; }
    else if (d.deg == 1) { r.deg = 1; r.c[1] = 1; r.c[0] = d.u0; }
    else { r.deg = 2; r.c[2] = 1; r.c[1] = d.u1; r.c[0] = d.u0; }
    return r;
}
static Poly poly_from_div_v(Div d) {
    Poly r = poly_zero();
    if (d.deg == 0) return r;
    if (d.deg == 1) { r.deg = 0; r.c[0] = d.v0; poly_trim(&r); return r; }
    r.deg = 1; r.c[1] = d.v1; r.c[0] = d.v0; poly_trim(&r); return r;
}
static Poly poly_add(Poly a, Poly b, uint32_t p) {
    Poly r = poly_zero(); int md = a.deg > b.deg ? a.deg : b.deg; r.deg = md;
    for (int i = 0; i <= md; i++) r.c[i] = fp_add(i <= a.deg ? a.c[i] : 0, i <= b.deg ? b.c[i] : 0, p);
    poly_trim(&r); return r;
}
static Poly poly_sub(Poly a, Poly b, uint32_t p) {
    Poly r = poly_zero(); int md = a.deg > b.deg ? a.deg : b.deg; r.deg = md;
    for (int i = 0; i <= md; i++) r.c[i] = fp_sub(i <= a.deg ? a.c[i] : 0, i <= b.deg ? b.c[i] : 0, p);
    poly_trim(&r); return r;
}
static Poly poly_mul(Poly a, Poly b, uint32_t p) {
    Poly r = poly_zero(); if (a.deg < 0 || b.deg < 0) return r; r.deg = a.deg + b.deg;
    for (int i = 0; i <= a.deg; i++)
        for (int j = 0; j <= b.deg; j++)
            r.c[i + j] = fp_add(r.c[i + j], fp_mul(a.c[i], b.c[j], p), p);
    poly_trim(&r); return r;
}
static void poly_divmod(Poly a, Poly b, uint32_t p, Poly *q_out, Poly *r_out) {
    Poly q = poly_zero(), r = a;
    if (r.deg < b.deg) { if (q_out) *q_out = q; if (r_out) *r_out = r; return; }
    uint32_t inv_lb = fp_inv(b.c[b.deg], p); q.deg = r.deg - b.deg;
    for (int i = r.deg - b.deg; i >= 0; i--) {
        uint32_t coeff = fp_mul(r.c[i + b.deg], inv_lb, p); q.c[i] = coeff;
        if (coeff != 0)
            for (int j = 0; j <= b.deg; j++)
                r.c[i + j] = fp_sub(r.c[i + j], fp_mul(coeff, b.c[j], p), p);
    }
    poly_trim(&q); poly_trim(&r);
    if (q_out) { *q_out = q; }
    if (r_out) { *r_out = r; }
}
static Poly poly_monic(Poly a, uint32_t p) {
    if (a.deg < 0) return a;
    uint32_t inv = fp_inv(a.c[a.deg], p);
    for (int i = 0; i <= a.deg; i++) a.c[i] = fp_mul(a.c[i], inv, p);
    return a;
}
static void poly_xgcd(Poly a, Poly b, uint32_t p, Poly *d_out, Poly *s_out, Poly *t_out) {
    Poly old_r = a, r = b, old_s = poly_zero(), s = poly_zero(), old_t = poly_zero(), t = poly_zero();
    old_s.deg = 0; old_s.c[0] = 1; t.deg = 0; t.c[0] = 1;
    while (r.deg >= 0) {
        Poly q, nr; poly_divmod(old_r, r, p, &q, &nr); old_r = r; r = nr;
        Poly ns = poly_sub(old_s, poly_mul(q, s, p), p); old_s = s; s = ns;
        Poly nt = poly_sub(old_t, poly_mul(q, t, p), p); old_t = t; t = nt;
    }
    if (old_r.deg >= 0) {
        uint32_t inv = fp_inv(old_r.c[old_r.deg], p);
        for (int i = 0; i <= old_r.deg; i++) old_r.c[i] = fp_mul(old_r.c[i], inv, p);
        for (int i = 0; i <= old_s.deg; i++) old_s.c[i] = fp_mul(old_s.c[i], inv, p);
        for (int i = 0; i <= old_t.deg; i++) old_t.c[i] = fp_mul(old_t.c[i], inv, p);
    }
    *d_out = old_r; *s_out = old_s; *t_out = old_t;
}

static Div div_add_general(Div D1, Div D2, const CurveParams *cp) {
    if (D1.deg == 0) return D2;
    if (D2.deg == 0) return D1;
    uint32_t p = cp->p;
    Poly f = poly_from_f(cp), u1 = poly_from_div_u(D1), v1 = poly_from_div_v(D1);
    Poly u2 = poly_from_div_u(D2), v2 = poly_from_div_v(D2);
    Poly d1, e1, e2, d, c1, c2;
    poly_xgcd(u1, u2, p, &d1, &e1, &e2);
    poly_xgcd(d1, poly_add(v1, v2, p), p, &d, &c1, &c2);
    Poly s1 = poly_mul(c1, e1, p), s2 = poly_mul(c1, e2, p), s3 = c2, u, rem_dummy;
    poly_divmod(poly_mul(u1, u2, p), poly_mul(d, d, p), p, &u, &rem_dummy);
    Poly num = poly_add(
        poly_add(poly_mul(poly_mul(s1, u1, p), v2, p),
                 poly_mul(poly_mul(s2, u2, p), v1, p), p),
        poly_mul(s3, poly_add(poly_mul(v1, v2, p), f, p), p), p);
    Poly v_full, v;
    poly_divmod(num, d, p, &v_full, &rem_dummy);
    poly_divmod(v_full, u, p, &rem_dummy, &v);
    u = poly_monic(u, p);
    while (u.deg > 2) {
        Poly u_new, v_new;
        poly_divmod(poly_sub(f, poly_mul(v, v, p), p), u, p, &u_new, &rem_dummy);
        u_new = poly_monic(u_new, p);
        poly_divmod(poly_sub(poly_zero(), v, p), u_new, p, &rem_dummy, &v_new);
        u = u_new; v = v_new;
    }
    Div res = div_zero(); res.deg = u.deg;
    if (res.deg == 1) { res.u0 = u.c[0]; res.v0 = (v.deg >= 0) ? v.c[0] : 0; }
    else if (res.deg == 2) {
        res.u1 = u.c[1]; res.u0 = u.c[0];
        res.v1 = (v.deg >= 1) ? v.c[1] : 0; res.v0 = (v.deg >= 0) ? v.c[0] : 0;
    }
    return res;
}

static inline Div div_add_single(Div D1, Div D2, const CurveParams *cp) {
    if (__builtin_expect(D1.deg != 2 || D2.deg != 2, 0)) return div_add_general(D1, D2, cp);
    uint32_t p = cp->p; uint64_t m = cp->p_barrett;
    uint32_t z1 = fp_sub(D1.u1, D2.u1, p), z2 = fp_sub(D2.u0, D1.u0, p);
    uint32_t z3 = fp_add(fp_mul_b(D1.u1, z1, p, m), z2, p);
    uint32_t r  = fp_add(fp_mul_b(z2, z3, p, m), fp_mul_b(fp_mul_b(z1, z1, p, m), D1.u0, p, m), p);
    if (__builtin_expect(r == 0, 0)) return div_add_general(D1, D2, cp);
    uint32_t w0 = fp_sub(D1.v0, D2.v0, p), w1 = fp_sub(D1.v1, D2.v1, p);
    uint32_t sp1 = fp_add(fp_mul_b(w1, z2, p, m), fp_mul_b(w0, z1, p, m), p);
    if (__builtin_expect(sp1 == 0, 0)) return div_add_general(D1, D2, cp);
    uint32_t sp0 = fp_sub(fp_mul_b(w0, z3, p, m), fp_mul_b(fp_mul_b(w1, z1, p, m), D1.u0, p, m), p);

    uint32_t inv_rsp1 = fp_inv(fp_mul_b(r, sp1, p, m), p);
    uint32_t inv_sp1  = fp_mul_b(r, inv_rsp1, p, m);
    uint32_t s1       = fp_mul_b(fp_mul_b(sp1, sp1, p, m), inv_rsp1, p, m);
    uint32_t inv_s1   = fp_mul_b(r, inv_sp1, p, m);
    uint32_t inv_s1_2 = fp_mul_b(inv_s1, inv_s1, p, m);
    uint32_t s0pp     = fp_mul_b(sp0, inv_sp1, p, m);

    uint32_t A2 = fp_add(D2.u1, s0pp, p);
    uint32_t A1 = fp_add(fp_add(D2.u0, fp_mul_b(s0pp, D2.u1, p, m), p), fp_mul_b(inv_s1, D2.v1, p, m), p);
    uint32_t A0 = fp_add(fp_mul_b(s0pp, D2.u0, p, m), fp_mul_b(inv_s1, D2.v0, p, m), p);
    uint32_t B3 = fp_add(D1.u1, D2.u1, p);
    uint32_t B2 = fp_add(fp_add(D1.u0, D2.u0, p), fp_mul_b(D1.u1, D2.u1, p, m), p);
    uint32_t up1 = fp_sub(fp_sub(fp_add(A2, A2, p), inv_s1_2, p), B3, p);
    uint32_t up0 = fp_sub(fp_sub(fp_add(fp_mul_b(A2, A2, p, m), fp_add(A1, A1, p), p), B2, p), fp_mul_b(up1, B3, p, m), p);
    uint32_t t = fp_sub(A2, up1, p);
    uint32_t neg_s1 = fp_neg(s1, p);
    uint32_t vp1 = fp_mul_b(neg_s1, fp_sub(fp_sub(A1, up0, p), fp_mul_b(t, up1, p, m), p), p, m);
    uint32_t vp0 = fp_mul_b(neg_s1, fp_sub(A0, fp_mul_b(t, up0, p, m), p), p, m);
    return (Div){2, up1, up0, vp1, vp0};
}

/* MONTGOMERY BATCH-INVERSION CANTOR TOPLAMA (B = 32 ekleme basina YALNIZCA 1 fp_inv!) */
static void batch_div_add_odd(
    Div * restrict D1, const Div * restrict D2_arr, const int * restrict step_idx, const CurveParams *cp
) {
    uint32_t p = cp->p; uint64_t m = cp->p_barrett;
    uint32_t r_arr[BATCH_B], sp1_arr[BATCH_B], sp0_arr[BATCH_B];
    uint32_t denom[BATCH_B], pref[BATCH_B], inv_d[BATCH_B];
    uint8_t  fb[BATCH_B];

    for (int i = 0; i < BATCH_B; i++) {
        Div a = D1[i], b = D2_arr[step_idx[i]];
        if (__builtin_expect(a.deg != 2 || b.deg != 2, 0)) { fb[i] = 1; denom[i] = 1; continue; }
        uint32_t z1 = fp_sub(a.u1, b.u1, p), z2 = fp_sub(b.u0, a.u0, p);
        uint32_t z3 = fp_add(fp_mul_b(a.u1, z1, p, m), z2, p);
        uint32_t rv = fp_add(fp_mul_b(z2, z3, p, m), fp_mul_b(fp_mul_b(z1, z1, p, m), a.u0, p, m), p);
        uint32_t w0 = fp_sub(a.v0, b.v0, p), w1 = fp_sub(a.v1, b.v1, p);
        uint32_t sp1 = fp_add(fp_mul_b(w1, z2, p, m), fp_mul_b(w0, z1, p, m), p);
        if (__builtin_expect(rv == 0 || sp1 == 0, 0)) { fb[i] = 1; denom[i] = 1; continue; }
        fb[i] = 0; r_arr[i] = rv; sp1_arr[i] = sp1;
        sp0_arr[i] = fp_sub(fp_mul_b(w0, z3, p, m), fp_mul_b(fp_mul_b(w1, z1, p, m), a.u0, p, m), p);
        denom[i] = fp_mul_b(rv, sp1, p, m);
    }

    pref[0] = denom[0];
    for (int i = 1; i < BATCH_B; i++) pref[i] = fp_mul_b(pref[i - 1], denom[i], p, m);
    uint32_t inv_acc = fp_inv(pref[BATCH_B - 1], p);
    for (int i = BATCH_B - 1; i > 0; i--) {
        inv_d[i] = fp_mul_b(pref[i - 1], inv_acc, p, m);
        inv_acc  = fp_mul_b(inv_acc, denom[i], p, m);
    }
    inv_d[0] = inv_acc;

    for (int i = 0; i < BATCH_B; i++) {
        Div b = D2_arr[step_idx[i]];
        if (__builtin_expect(fb[i], 0)) { D1[i] = div_add_general(D1[i], b, cp); continue; }
        Div a = D1[i];
        uint32_t rv = r_arr[i], sp1 = sp1_arr[i], sp0 = sp0_arr[i];
        uint32_t inv_rsp1 = inv_d[i];
        uint32_t inv_sp1  = fp_mul_b(rv, inv_rsp1, p, m);
        uint32_t s1       = fp_mul_b(fp_mul_b(sp1, sp1, p, m), inv_rsp1, p, m);
        uint32_t inv_s1   = fp_mul_b(rv, inv_sp1, p, m);
        uint32_t inv_s1_2 = fp_mul_b(inv_s1, inv_s1, p, m);
        uint32_t s0pp     = fp_mul_b(sp0, inv_sp1, p, m);

        uint32_t A2 = fp_add(b.u1, s0pp, p);
        uint32_t A1 = fp_add(fp_add(b.u0, fp_mul_b(s0pp, b.u1, p, m), p), fp_mul_b(inv_s1, b.v1, p, m), p);
        uint32_t A0 = fp_add(fp_mul_b(s0pp, b.u0, p, m), fp_mul_b(inv_s1, b.v0, p, m), p);
        uint32_t B3 = fp_add(a.u1, b.u1, p);
        uint32_t B2 = fp_add(fp_add(a.u0, b.u0, p), fp_mul_b(a.u1, b.u1, p, m), p);
        uint32_t up1 = fp_sub(fp_sub(fp_add(A2, A2, p), inv_s1_2, p), B3, p);
        uint32_t up0 = fp_sub(fp_sub(fp_add(fp_mul_b(A2, A2, p, m), fp_add(A1, A1, p), p), B2, p), fp_mul_b(up1, B3, p, m), p);
        uint32_t t = fp_sub(A2, up1, p);
        uint32_t neg_s1 = fp_neg(s1, p);
        uint32_t vp1 = fp_mul_b(neg_s1, fp_sub(fp_sub(A1, up0, p), fp_mul_b(t, up1, p, m), p), p, m);
        uint32_t vp0 = fp_mul_b(neg_s1, fp_sub(A0, fp_mul_b(t, up0, p, m), p), p, m);
        D1[i] = (Div){2, up1, up0, vp1, vp0};
    }
}

static void batch_fp_sqrt_3mod4(const uint32_t * restrict in, int32_t * restrict out, const CurveParams *cp) {
    uint32_t p = cp->p, pinv = cp->p_inv_neg32, R1 = cp->mont_R1, R2 = cp->mont_R2;
    uint64_t m = cp->p_barrett;
    uint32_t acc[BATCH_B], base[BATCH_B];
    for (int i = 0; i < BATCH_B; i++) {
        acc[i] = R1;
        base[i] = fp_mont_mul(in[i], R2, p, pinv);
    }
    uint32_t e = cp->exp_3mod4;
    while (e > 0) {
        if (e & 1u) for (int i = 0; i < BATCH_B; i++) acc[i] = fp_mont_mul(acc[i], base[i], p, pinv);
        e >>= 1;
        if (e > 0)  for (int i = 0; i < BATCH_B; i++) base[i] = fp_mont_mul(base[i], base[i], p, pinv);
    }
    for (int i = 0; i < BATCH_B; i++) {
        uint32_t r = fp_mont_mul(acc[i], 1u, p, pinv);
        if (in[i] == 0) out[i] = 0;
        else if (fp_mul_b(r, r, p, m) == in[i]) out[i] = (int32_t)r;
        else out[i] = -1;
    }
}

static Div div_mul(uint64_t k, Div base, const CurveParams *cp) {
    Div acc = div_zero(), cur = base;
    while (k > 0) {
        if (k & 1u) acc = div_add_single(acc, cur, cp);
        cur = div_add_single(cur, cur, cp);
        k >>= 1;
    }
    return acc;
}

static void fast_init_steps(
    const CurveParams *cp, Div D1, Div D2, uint64_t *rng,
    int count, uint64_t *sa, uint64_t *sb, Div *sD
) {
    uint64_t r = cp->r;
    for (int i = 0; i < 2 && i < count; i++) {
        sa[i] = 1 + (xorshift64(rng) % (r - 1));
        sb[i] = 1 + (xorshift64(rng) % (r - 1));
        sD[i] = div_add_single(div_mul(sa[i], D1, cp), div_mul(sb[i], D2, cp), cp);
    }
    for (int i = 2; i < count; i++) {
        int j = (int)(xorshift64(rng) % (uint64_t)i);
        sa[i] = fr_add(sa[i - 1], sa[j], r);
        sb[i] = fr_add(sb[i - 1], sb[j], r);
        sD[i] = div_add_single(sD[i - 1], sD[j], cp);
    }
}

static void fast_init_walkers(
    const CurveParams *cp, Div D1, Div D2, const uint64_t *sa, const uint64_t *sb,
    const Div *sD, int step_mask, uint64_t *rng,
    uint64_t *ca, uint64_t *cb, Div *cD
) {
    uint64_t r = cp->r;
    ca[0] = 1 + (xorshift64(rng) % (r - 1));
    cb[0] = 1 + (xorshift64(rng) % (r - 1));
    cD[0] = div_add_single(div_mul(ca[0], D1, cp), div_mul(cb[0], D2, cp), cp);
    for (int i = 1; i < BATCH_B; i++) {
        int idx = (int)(xorshift64(rng) & (uint64_t)step_mask);
        ca[i] = fr_add(ca[i - 1], sa[idx], r);
        cb[i] = fr_add(cb[i - 1], sb[idx], r);
        cD[i] = div_add_single(cD[i - 1], sD[idx], cp);
    }
}

static int div_check_valid(Div d, const CurveParams *cp) {
    if (d.deg == 0) return 1;
    Poly f = poly_from_f(cp), u = poly_from_div_u(d), v = poly_from_div_v(d), rem;
    poly_divmod(poly_sub(poly_mul(v, v, cp->p), f, cp->p), u, cp->p, NULL, &rem);
    return rem.deg < 0;
}

static Div find_generator_and_init_mu(CurveParams *cp) {
    uint32_t p = cp->p; uint64_t m = cp->p_barrett;
    uint32_t xs[2], ys[2]; int got = 0;
    for (uint32_t x = 1; x < p && got < 2; x++) {
        uint32_t rhs = eval_f(cp, x); if (rhs == 0) continue;
        uint32_t y = fp_pow_b(rhs, cp->exp_3mod4, p, m);
        if (fp_mul_b(y, y, p, m) == rhs) { xs[got] = x; ys[got] = y; got++; }
    }
    if (got < 2) { fprintf(stderr, "HATA: uretec noktasi bulunamadi!\n"); exit(1); }
    uint32_t u1 = fp_neg(fp_add(xs[0], xs[1], p), p);
    uint32_t u0 = fp_mul_b(xs[0], xs[1], p, m);
    uint32_t inv_dx = fp_inv(fp_sub(xs[1], xs[0], p), p);
    uint32_t v1 = fp_mul_b(fp_sub(ys[1], ys[0], p), inv_dx, p, m);
    uint32_t v0 = fp_sub(ys[0], fp_mul_b(v1, xs[0], p, m), p);
    Div G = {2, u1, u0, v1, v0};

    if (!div_check_valid(G, cp) || div_mul(cp->r, G, cp).deg != 0) {
        fprintf(stderr, "HATA: r*G != 0 (p=%u r=%" PRIu64 ")\n", cp->p, cp->r); exit(1);
    }
    Div sG = div_sigma(G, cp);
    uint64_t g_r = 2, mu0 = 1;
    while (mu0 == 1) { mu0 = fr_pow(g_r, (cp->r - 1) / 5, cp->r); g_r++; }
    uint64_t cand = mu0, mu = 0;
    for (int j = 1; j <= 4; j++) {
        if (div_eq(div_mul(cand, G, cp), sG)) { mu = cand; break; }
        cand = fr_mul(cand, mu0, cp->r);
    }
    if (mu == 0) { fprintf(stderr, "HATA: mu_5 ozdegeri bulunamadi!\n"); exit(1); }
    cp->mu_pow[0] = 1;
    for (int j = 1; j < 5; j++) cp->mu_pow[j] = fr_mul(cp->mu_pow[j - 1], mu, cp->r);
    for (int j = 0; j < 5; j++) {
        cp->mu_signed[j] = cp->mu_pow[j];
        cp->mu_signed[5 + j] = fr_neg(cp->mu_pow[j], cp->r);
    }
    return G;
}

static void self_test_batch_engines(const CurveParams *cp, Div G) {
    uint64_t rng = 0xabcdef0123456789ULL ^ cp->p;
    Div steps[16];
    for (int i = 0; i < 16; i++) steps[i] = div_mul(1 + (xorshift64(&rng) % (cp->r - 1)), G, cp);
    Div cur[BATCH_B], ref[BATCH_B];
    for (int i = 0; i < BATCH_B; i++) {
        cur[i] = div_mul(1 + (xorshift64(&rng) % (cp->r - 1)), G, cp);
        ref[i] = cur[i];
    }
    int idxs[BATCH_B];
    for (int round = 0; round < 100; round++) {
        for (int i = 0; i < BATCH_B; i++) idxs[i] = (int)(xorshift64(&rng) & 15u);
        batch_div_add_odd(cur, steps, idxs, cp);
        for (int i = 0; i < BATCH_B; i++) {
            ref[i] = div_add_general(ref[i], steps[idxs[i]], cp);
            if (!div_eq(cur[i], ref[i])) { fprintf(stderr, "BATCH CANTOR HATASI!\n"); exit(1); }
        }
    }
    uint32_t sq_in[BATCH_B]; int32_t sq_out[BATCH_B];
    for (int round = 0; round < 100; round++) {
        for (int i = 0; i < BATCH_B; i++) sq_in[i] = (uint32_t)(xorshift64(&rng) % cp->p);
        batch_fp_sqrt_3mod4(sq_in, sq_out, cp);
        for (int i = 0; i < BATCH_B; i++) {
            uint32_t ref_r = fp_pow_b(sq_in[i], cp->exp_3mod4, cp->p, cp->p_barrett);
            int32_t exp_r = (sq_in[i] == 0) ? 0 : (fp_mul_b(ref_r, ref_r, cp->p, cp->p_barrett) == sq_in[i] ? (int32_t)ref_r : -1);
            if (sq_out[i] != exp_r) { fprintf(stderr, "BATCH SQRT HATASI!\n"); exit(1); }
        }
    }
    printf("[Self-Test] Montgomery Batch-Inversion Cantor (B=%d, %d/%d) + Mont32 Batch Sqrt (%d/%d) + Barrett F_p DOGRULANDI!\n",
           BATCH_B, 100 * BATCH_B, 100 * BATCH_B, 100 * BATCH_B, 100 * BATCH_B);
}

/* =========================================================================
 * 5. Reusable Arena + Paralel Lock-Free Orbit Map + Immutable-Edge Parallel DSU
 * ========================================================================= */

static inline void canon_orbit_x(
    uint32_t x, const CurveParams *cp,
    uint32_t *x_bar_out, uint8_t *pow_out
) {
    uint32_t p = cp->p; uint64_t m = cp->p_barrett;
    uint32_t best = x; int best_j = 0;
    for (int j = 1; j < 5; j++) {
        uint32_t cand = fp_mul_b(x, cp->zeta_pow[j], p, m);
        if (cand < best) { best = cand; best_j = j; }
    }
    *x_bar_out = best;
    *pow_out = (uint8_t)((5 - best_j) % 5);
}

/*
 * 32-Byte Unified Open-Addressing Immutable-Edge DSU Slotu (id_map TAMAMEN YOK!):
 *   - key_xbar: 0 = bos, >0 = x_bar kanonik yorunge kimligi (tek DRAM erisiminde hem lookup hem DSU!)
 *   - parent: 0 = kok, >0 = ebeveyn_slot + 1. Bir kez 0 -> (ru+1) olduktan sonra (parent, alpha, beta, gamma)
 *     SONSUZA DEK SABIT (IMMUTABLE) kalir => find_to_root %100 LOCK-FREE / WAIT-FREE!
 *   - E/V = 0.50'de yalnizca ~0.632*V dugum ziyaret edilir => 42b: 8MB (L2 cache'e sigar!), 44b: 16MB, 46b: 32MB!
 */
typedef struct {
    _Atomic uint32_t key_xbar;   /* 4 B: 0 = bos */
    _Atomic uint32_t parent;     /* 4 B: 0 = kok, >0 = (slot + 1) */
    uint64_t beta;               /* 8 B */
    uint64_t gamma;              /* 8 B */
    uint32_t size_m1;            /* 4 B */
    uint16_t pin_slot;           /* 2 B */
    uint8_t  alpha_pin;          /* 1 B: bit 0..3 = alpha_code (mu_10), bit 7 = pinned */
    _Atomic uint8_t lock;        /* 1 B: per-root spinlock */
} UnifiedDsuSlot; /* Tam 32 byte! */

typedef struct {
    UnifiedDsuSlot *tbl;
    size_t tbl_cap;
    uint64_t *pin_b;
    uint64_t *pin_g;
} BicyclicArena;

static BicyclicArena g_arena = {NULL, 0, NULL, NULL};

static void arena_ensure(size_t need_slots) {
    if (g_arena.tbl_cap < need_slots) {
        free(g_arena.tbl);
        g_arena.tbl = (UnifiedDsuSlot *)malloc(need_slots * sizeof(UnifiedDsuSlot));
        g_arena.tbl_cap = need_slots;
        memset((void *)g_arena.tbl, 0, need_slots * sizeof(UnifiedDsuSlot));
    }
    if (!g_arena.pin_b) {
        g_arena.pin_b = (uint64_t *)malloc(MAX_PINS * sizeof(uint64_t));
        g_arena.pin_g = (uint64_t *)malloc(MAX_PINS * sizeof(uint64_t));
    }
}

typedef struct {
    const CurveParams *cp;
    uint64_t r;
    UnifiedDsuSlot *tbl;
    uint32_t mask;
    uint64_t *pin_b;
    uint64_t *pin_g;
    _Alignas(64) _Atomic uint32_t pin_count;
} ParallelWeightedDSU;

static inline uint32_t xbar_hash(uint32_t x_bar, uint32_t mask) {
    uint32_t h = x_bar * 2654435761u;
    h ^= h >> 16;
    return h & mask;
}

static inline uint32_t unified_find_or_insert_mt(
    UnifiedDsuSlot *tbl, uint32_t mask, uint32_t x_bar, uint32_t start_slot
) {
    uint32_t slot = start_slot;
    for (;;) {
        uint32_t k = atomic_load_explicit(&tbl[slot].key_xbar, memory_order_relaxed);
        if (__builtin_expect(k == x_bar, 1)) return slot;
        if (k == 0u) {
            uint32_t exp = 0u;
            if (atomic_compare_exchange_strong_explicit(
                    &tbl[slot].key_xbar, &exp, x_bar,
                    memory_order_relaxed, memory_order_relaxed)) {
                return slot;
            }
            if (exp == x_bar) return slot;
        }
        slot = (slot + 1u) & mask;
    }
}

static inline uint32_t unified_find_or_insert_st(
    UnifiedDsuSlot *tbl, uint32_t mask, uint32_t x_bar, uint32_t start_slot
) {
    uint32_t slot = start_slot;
    for (;;) {
        uint32_t k = atomic_load_explicit(&tbl[slot].key_xbar, memory_order_relaxed);
        if (__builtin_expect(k == x_bar, 1)) return slot;
        if (k == 0u) {
            atomic_store_explicit(&tbl[slot].key_xbar, x_bar, memory_order_relaxed);
            return slot;
        }
        slot = (slot + 1u) & mask;
    }
}

static inline void node_lock(UnifiedDsuSlot *n) {
    while (atomic_exchange_explicit(&n->lock, 1u, memory_order_acquire) != 0u) {
        while (atomic_load_explicit(&n->lock, memory_order_relaxed) != 0u) {
#if defined(__aarch64__)
            __asm__ volatile("yield" ::: "memory");
#endif
        }
    }
}

static inline void node_unlock(UnifiedDsuSlot *n) {
    atomic_store_explicit(&n->lock, 0u, memory_order_release);
}

static inline void pdsu_advance_to_root(
    const ParallelWeightedDSU *d, uint32_t *cur_io,
    uint8_t *ac_io, uint64_t *b_io, uint64_t *g_io
) {
    const UnifiedDsuSlot *tbl = d->tbl;
    const CurveParams *cp = d->cp;
    uint64_t r = d->r;
    double inv_r = cp->inv_r_dbl;
    uint32_t cur = *cur_io;
    uint8_t ac = *ac_io;
    uint64_t b = *b_io, g = *g_io;
    for (;;) {
        uint32_t p1 = atomic_load_explicit(&tbl[cur].parent, memory_order_acquire);
        if (__builtin_expect(p1 == 0u, 1)) break;
        if (ac == 0u) {
            b = fr_add(b, tbl[cur].beta, r);
            g = fr_add(g, tbl[cur].gamma, r);
        } else if (ac == 5u) {
            b = fr_sub(b, tbl[cur].beta, r);
            g = fr_sub(g, tbl[cur].gamma, r);
        } else {
            uint64_t ax = cp->mu_signed[ac];
            b = fr_add(b, fr_mul_fast(ax, tbl[cur].beta, r, inv_r), r);
            g = fr_add(g, fr_mul_fast(ax, tbl[cur].gamma, r, inv_r), r);
        }
        ac = cp->mu_mul[ac][tbl[cur].alpha_pin & 0x0Fu];
        cur = p1 - 1u;
    }
    *cur_io = cur; *ac_io = ac; *b_io = b; *g_io = g;
}

static int pdsu_add_edge_mt(
    ParallelWeightedDSU *d, uint32_t u, uint32_t v,
    uint8_t c1_code, uint8_t c2_code,
    uint64_t a, uint64_t b,
    uint64_t *k_out, int *collapse_type_out
) {
    const CurveParams *cp = d->cp;
    uint64_t r = d->r;
    UnifiedDsuSlot *tbl = d->tbl;

    uint32_t ru = u, rv = v;
    uint8_t auc = 0, avc = 0;
    uint64_t bu = 0, gu = 0, bv = 0, gv = 0;

    for (;;) {
        pdsu_advance_to_root(d, &ru, &auc, &bu, &gu);
        pdsu_advance_to_root(d, &rv, &avc, &bv, &gv);

        if (ru == rv) {
            node_lock(&tbl[ru]);
            if (atomic_load_explicit(&tbl[ru].parent, memory_order_relaxed) != 0u) {
                node_unlock(&tbl[ru]);
                continue;
            }
            uint64_t c1 = cp->mu_signed[c1_code], c2 = cp->mu_signed[c2_code];
            uint64_t au = cp->mu_signed[auc], av = cp->mu_signed[avc];
            uint64_t A = fr_add(fr_mul(c1, au, r), fr_mul(c2, av, r), r);
            uint64_t B = fr_sub(a, fr_add(fr_mul(c1, bu, r), fr_mul(c2, bv, r), r), r);
            uint64_t C = fr_sub(b, fr_add(fr_mul(c1, gu, r), fr_mul(c2, gv, r), r), r);
            if (A == 0) {
                node_unlock(&tbl[ru]);
                if (C != 0) {
                    *k_out = fr_mul(fr_neg(B, r), fr_inv(C, r), r);
                    *collapse_type_out = 1;
                    return 1;
                }
                return 0;
            }
            uint64_t invA = fr_inv(A, r);
            uint64_t nb = fr_mul(B, invA, r), ng = fr_mul(C, invA, r);
            if (!(tbl[ru].alpha_pin & 0x80u)) {
                uint32_t ps = atomic_fetch_add_explicit(&d->pin_count, 1u, memory_order_relaxed);
                if (ps < MAX_PINS) {
                    d->pin_b[ps] = nb; d->pin_g[ps] = ng;
                    tbl[ru].pin_slot = (uint16_t)ps;
                    tbl[ru].alpha_pin |= 0x80u;
                }
                node_unlock(&tbl[ru]);
                return 0;
            } else {
                uint32_t ps = tbl[ru].pin_slot;
                uint64_t pb = d->pin_b[ps], pg = d->pin_g[ps];
                node_unlock(&tbl[ru]);
                uint64_t dg = fr_sub(pg, ng, r);
                if (dg != 0) {
                    uint64_t db = fr_sub(nb, pb, r);
                    *k_out = fr_mul(db, fr_inv(dg, r), r);
                    *collapse_type_out = 2;
                    return 1;
                }
                return 0;
            }
        }

        uint32_t lo = ru < rv ? ru : rv;
        uint32_t hi = ru < rv ? rv : ru;
        node_lock(&tbl[lo]);
        node_lock(&tbl[hi]);
        if (atomic_load_explicit(&tbl[ru].parent, memory_order_relaxed) != 0u ||
            atomic_load_explicit(&tbl[rv].parent, memory_order_relaxed) != 0u) {
            node_unlock(&tbl[hi]);
            node_unlock(&tbl[lo]);
            continue;
        }

        uint64_t c1 = cp->mu_signed[c1_code], c2 = cp->mu_signed[c2_code];
        UnifiedDsuSlot *nru = &tbl[ru], *nrv = &tbl[rv];
        int pu = (nru->alpha_pin & 0x80u) != 0u;
        int pv = (nrv->alpha_pin & 0x80u) != 0u;
        if (__builtin_expect(pu && pv, 0)) {
            uint64_t au = cp->mu_signed[auc], av = cp->mu_signed[avc];
            uint32_t psu = nru->pin_slot, psv = nrv->pin_slot;
            uint64_t pbu = d->pin_b[psu], pgu = d->pin_g[psu];
            uint64_t pbv = d->pin_b[psv], pgv = d->pin_g[psv];
            node_unlock(&tbl[hi]);
            node_unlock(&tbl[lo]);
            uint64_t lu_b = fr_add(fr_mul(au, pbu, r), bu, r);
            uint64_t lu_g = fr_add(fr_mul(au, pgu, r), gu, r);
            uint64_t lv_b = fr_add(fr_mul(av, pbv, r), bv, r);
            uint64_t lv_g = fr_add(fr_mul(av, pgv, r), gv, r);
            uint64_t lhs_b = fr_add(fr_mul(c1, lu_b, r), fr_mul(c2, lv_b, r), r);
            uint64_t lhs_g = fr_add(fr_mul(c1, lu_g, r), fr_mul(c2, lv_g, r), r);
            uint64_t dg = fr_sub(lhs_g, b, r);
            if (dg != 0) {
                uint64_t db = fr_sub(a, lhs_b, r);
                *k_out = fr_mul(db, fr_inv(dg, r), r);
                *collapse_type_out = 3;
                return 1;
            }
            return 0;
        }

        if (pv || (!pu && nrv->size_m1 > nru->size_m1)) {
            uint32_t ti = ru; ru = rv; rv = ti;
            UnifiedDsuSlot *tn = nru; nru = nrv; nrv = tn;
            uint8_t tc = c1_code; c1_code = c2_code; c2_code = tc;
            tc = auc; auc = avc; avc = tc;
            uint64_t tu = c1; c1 = c2; c2 = tu;
            tu = bu; bu = bv; bv = tu;
            tu = gu; gu = gv; gv = tu;
        }

        uint8_t denom_code = cp->mu_mul[c2_code][avc];
        uint8_t inv_d_code = cp->mu_inv[denom_code];
        uint64_t inv_d_val = cp->mu_signed[inv_d_code];
        uint8_t num_a_code = cp->mu_neg[cp->mu_mul[c1_code][auc]];
        double inv_r = cp->inv_r_dbl;
        uint64_t num_b = fr_sub(a, fr_add(fr_mul_fast(c1, bu, r, inv_r), fr_mul_fast(c2, bv, r, inv_r), r), r);
        uint64_t num_g = fr_sub(b, fr_add(fr_mul_fast(c1, gu, r, inv_r), fr_mul_fast(c2, gv, r, inv_r), r), r);

        nrv->alpha_pin = (nrv->alpha_pin & 0x80u) | cp->mu_mul[num_a_code][inv_d_code];
        nrv->beta      = fr_mul_fast(num_b, inv_d_val, r, inv_r);
        nrv->gamma     = fr_mul_fast(num_g, inv_d_val, r, inv_r);
        nru->size_m1  += nrv->size_m1 + 1u;
        atomic_store_explicit(&nrv->parent, ru + 1u, memory_order_release);

        node_unlock(&tbl[hi]);
        node_unlock(&tbl[lo]);
        return 0;
    }
}

static int pdsu_add_edge_st(
    ParallelWeightedDSU *d, uint32_t u, uint32_t v,
    uint8_t c1_code, uint8_t c2_code,
    uint64_t a, uint64_t b,
    uint64_t *k_out, int *collapse_type_out
) {
    const CurveParams *cp = d->cp;
    uint64_t r = d->r;
    UnifiedDsuSlot *tbl = d->tbl;

    uint32_t ru = u, rv = v;
    uint8_t auc = 0, avc = 0;
    uint64_t bu = 0, gu = 0, bv = 0, gv = 0;
    pdsu_advance_to_root(d, &ru, &auc, &bu, &gu);
    pdsu_advance_to_root(d, &rv, &avc, &bv, &gv);

    uint64_t c1 = cp->mu_signed[c1_code], c2 = cp->mu_signed[c2_code];
    if (__builtin_expect(ru == rv, 0)) {
        uint64_t au = cp->mu_signed[auc], av = cp->mu_signed[avc];
        uint64_t A = fr_add(fr_mul(c1, au, r), fr_mul(c2, av, r), r);
        uint64_t B = fr_sub(a, fr_add(fr_mul(c1, bu, r), fr_mul(c2, bv, r), r), r);
        uint64_t C = fr_sub(b, fr_add(fr_mul(c1, gu, r), fr_mul(c2, gv, r), r), r);
        if (A == 0) {
            if (C != 0) { *k_out = fr_mul(fr_neg(B, r), fr_inv(C, r), r); *collapse_type_out = 1; return 1; }
            return 0;
        }
        uint64_t invA = fr_inv(A, r);
        uint64_t nb = fr_mul(B, invA, r), ng = fr_mul(C, invA, r);
        if (!(tbl[ru].alpha_pin & 0x80u)) {
            uint32_t ps = (*(uint32_t *)&d->pin_count)++;
            if (ps < MAX_PINS) { d->pin_b[ps] = nb; d->pin_g[ps] = ng; tbl[ru].pin_slot = (uint16_t)ps; tbl[ru].alpha_pin |= 0x80u; }
            return 0;
        } else {
            uint32_t ps = tbl[ru].pin_slot;
            uint64_t dg = fr_sub(d->pin_g[ps], ng, r);
            if (dg != 0) { *k_out = fr_mul(fr_sub(nb, d->pin_b[ps], r), fr_inv(dg, r), r); *collapse_type_out = 2; return 1; }
            return 0;
        }
    }
    UnifiedDsuSlot *nru = &tbl[ru], *nrv = &tbl[rv];
    int pu = (nru->alpha_pin & 0x80u) != 0u;
    int pv = (nrv->alpha_pin & 0x80u) != 0u;
    if (__builtin_expect(pu && pv, 0)) {
        uint64_t au = cp->mu_signed[auc], av = cp->mu_signed[avc];
        uint32_t psu = nru->pin_slot, psv = nrv->pin_slot;
        uint64_t lu_b = fr_add(fr_mul(au, d->pin_b[psu], r), bu, r);
        uint64_t lu_g = fr_add(fr_mul(au, d->pin_g[psu], r), gu, r);
        uint64_t lv_b = fr_add(fr_mul(av, d->pin_b[psv], r), bv, r);
        uint64_t lv_g = fr_add(fr_mul(av, d->pin_g[psv], r), gv, r);
        uint64_t lhs_b = fr_add(fr_mul(c1, lu_b, r), fr_mul(c2, lv_b, r), r);
        uint64_t lhs_g = fr_add(fr_mul(c1, lu_g, r), fr_mul(c2, lv_g, r), r);
        uint64_t dg = fr_sub(lhs_g, b, r);
        if (dg != 0) { *k_out = fr_mul(fr_sub(a, lhs_b, r), fr_inv(dg, r), r); *collapse_type_out = 3; return 1; }
        return 0;
    }
    if (pv || (!pu && nrv->size_m1 > nru->size_m1)) {
        uint32_t ti = ru; ru = rv; rv = ti;
        UnifiedDsuSlot *tn = nru; nru = nrv; nrv = tn;
        uint8_t tc = c1_code; c1_code = c2_code; c2_code = tc;
        tc = auc; auc = avc; avc = tc;
        uint64_t tu = c1; c1 = c2; c2 = tu;
        tu = bu; bu = bv; bv = tu;
        tu = gu; gu = gv; gv = tu;
    }
    uint8_t denom_code = cp->mu_mul[c2_code][avc];
    uint8_t inv_d_code = cp->mu_inv[denom_code];
    uint64_t inv_d_val = cp->mu_signed[inv_d_code];
    uint8_t num_a_code = cp->mu_neg[cp->mu_mul[c1_code][auc]];
    double inv_r = cp->inv_r_dbl;
    uint64_t num_b = fr_sub(a, fr_add(fr_mul_fast(c1, bu, r, inv_r), fr_mul_fast(c2, bv, r, inv_r), r), r);
    uint64_t num_g = fr_sub(b, fr_add(fr_mul_fast(c1, gu, r, inv_r), fr_mul_fast(c2, gv, r, inv_r), r), r);
    nrv->alpha_pin = (nrv->alpha_pin & 0x80u) | cp->mu_mul[num_a_code][inv_d_code];
    nrv->beta      = fr_mul_fast(num_b, inv_d_val, r, inv_r);
    nrv->gamma     = fr_mul_fast(num_g, inv_d_val, r, inv_r);
    nru->size_m1  += nrv->size_m1 + 1u;
    atomic_store_explicit(&nrv->parent, ru + 1u, memory_order_relaxed);
    return 0;
}

typedef struct {
    uint32_t x1_bar, x2_bar;
    uint32_t h1, h2;
    uint8_t  c1_code, c2_code;
    uint64_t a, b;
} MappedEdgeItem;

typedef struct {
    const CurveParams *cp;
    Div D1, D2;
    const uint64_t *step_a;
    const uint64_t *step_b;
    const Div *step_D;
    ParallelWeightedDSU *pdsu;
    atomic_int *solved;
    pthread_mutex_t *win_mtx;
    uint64_t *k_found;
    int *collapse_type;
    int batch_cap;
    int tid;
    uint64_t seed;
    uint64_t local_steps;
    uint64_t local_edges;
} ParallelICWorkerCtx;

static void *parallel_ic_worker_fn(void *arg_void) {
#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
    ParallelICWorkerCtx *w = (ParallelICWorkerCtx *)arg_void;
    const CurveParams *cp = w->cp;
    uint32_t p = cp->p; uint64_t m = cp->p_barrett; uint64_t r = cp->r;
    int bcap = w->batch_cap;
    ParallelWeightedDSU *pdsu = w->pdsu;
    UnifiedDsuSlot *tbl = pdsu->tbl;
    uint32_t mask = pdsu->mask;

    uint64_t rng = w->seed ^ (0x9e3779b97f4a7c15ULL * (uint64_t)(w->tid + 1));
    uint64_t cur_a[BATCH_B], cur_b[BATCH_B];
    Div cur_D[BATCH_B];
    fast_init_walkers(cp, w->D1, w->D2, w->step_a, w->step_b, w->step_D, 15, &rng, cur_a, cur_b, cur_D);

    uint64_t steps = 0, edges = 0;
    int idxs[BATCH_B];
    uint32_t deltas[BATCH_B];
    int32_t sqs[BATCH_B];
    MappedEdgeItem buf[EDGE_BATCH_CAP];
    int blen = 0;

    while (!atomic_load_explicit(w->solved, memory_order_relaxed)) {
        for (int i = 0; i < BATCH_B; i++) {
            int idx = (int)(xorshift64(&rng) & 15u);
            idxs[i] = idx;
            cur_a[i] = fr_add(cur_a[i], w->step_a[idx], r);
            cur_b[i] = fr_add(cur_b[i], w->step_b[idx], r);
        }
        batch_div_add_odd(cur_D, w->step_D, idxs, cp);
        steps += BATCH_B;

        for (int i = 0; i < BATCH_B; i++) {
            uint32_t u0 = cur_D[i].u0, u1 = cur_D[i].u1;
            uint32_t f4 = fp_add(u0, u0, p); f4 = fp_add(f4, f4, p);
            deltas[i] = fp_sub(fp_mul_b(u1, u1, p, m), f4, p);
        }
        batch_fp_sqrt_3mod4(deltas, sqs, cp);

        for (int i = 0; i < BATCH_B; i++) {
            if (cur_D[i].deg != 2 || sqs[i] < 0) continue;
            uint32_t neg_u1 = fp_neg(cur_D[i].u1, p);
            uint32_t sq = (uint32_t)sqs[i];
            uint32_t x1 = fp_mul_b(fp_add(neg_u1, sq, p), cp->inv2, p, m);
            uint32_t x2 = fp_mul_b(fp_sub(neg_u1, sq, p), cp->inv2, p, m);
            if (x1 == 0 || x2 == 0) continue;
            uint32_t y1 = fp_add(fp_mul_b(cur_D[i].v1, x1, p, m), cur_D[i].v0, p);
            uint32_t y2 = fp_add(fp_mul_b(cur_D[i].v1, x2, p, m), cur_D[i].v0, p);
            if (y1 == 0 || y2 == 0) continue;

            uint32_t x1_bar, x2_bar; uint8_t pow1, pow2;
            canon_orbit_x(x1, cp, &x1_bar, &pow1);
            canon_orbit_x(x2, cp, &x2_bar, &pow2);

            uint8_t c1_code = (y1 > p - y1) ? (uint8_t)(5 + pow1) : pow1;
            uint8_t c2_code = (y2 > p - y2) ? (uint8_t)(5 + pow2) : pow2;

            buf[blen++] = (MappedEdgeItem){
                x1_bar, x2_bar, xbar_hash(x1_bar, mask), xbar_hash(x2_bar, mask),
                c1_code, c2_code, cur_a[i], cur_b[i]
            };
            if (blen >= bcap) {
                int pref_end = blen < 16 ? blen : 16;
                for (int j = 0; j < pref_end; j++) {
                    __builtin_prefetch(&tbl[buf[j].h1], 1, 1);
                    __builtin_prefetch(&tbl[buf[j].h2], 1, 1);
                }
                for (int j = 0; j < blen; j++) {
                    if (j + 16 < blen) {
                        __builtin_prefetch(&tbl[buf[j + 16].h1], 1, 1);
                        __builtin_prefetch(&tbl[buf[j + 16].h2], 1, 1);
                    }
                    uint32_t u_slot = unified_find_or_insert_mt(tbl, mask, buf[j].x1_bar, buf[j].h1);
                    uint32_t v_slot = unified_find_or_insert_mt(tbl, mask, buf[j].x2_bar, buf[j].h2);
                    edges++;
                    uint64_t cand_k = 0; int ctype = 0;
                    if (pdsu_add_edge_mt(pdsu, u_slot, v_slot,
                                         buf[j].c1_code, buf[j].c2_code,
                                         buf[j].a, buf[j].b, &cand_k, &ctype)) {
                        if (div_eq(div_mul(cand_k, w->D1, cp), w->D2)) {
                            pthread_mutex_lock(w->win_mtx);
                            if (!atomic_load_explicit(w->solved, memory_order_relaxed)) {
                                *w->k_found = cand_k;
                                *w->collapse_type = ctype;
                                atomic_store_explicit(w->solved, 1, memory_order_release);
                            }
                            pthread_mutex_unlock(w->win_mtx);
                            break;
                        }
                    }
                }
                blen = 0;
                if (atomic_load_explicit(w->solved, memory_order_relaxed)) break;
            }
        }
    }

    w->local_steps = steps;
    w->local_edges = edges;
    return NULL;
}

typedef struct {
    uint64_t k_found;
    uint64_t steps;
    uint64_t edges;
    int collapse_type;
    double elapsed_ms;
    double extra_ms;
    int extra_int;
} SolveResult;

static SolveResult solve_bicyclic_ic_fast(
    const CurveParams *cp, Div D1, Div D2, uint64_t seed, int num_threads,
    int *V_theory_out
) {
    int V_theory = (int)((double)cp->p / 10.0 + 0.5);
    *V_theory_out = V_theory;
    int T = num_threads < 1 ? 1 : (num_threads > 16 ? 16 : num_threads);

    size_t tbl_cap = 1024;
    while ((double)tbl_cap < 1.45 * (double)V_theory) tbl_cap <<= 1;
    arena_ensure(tbl_cap);

    double t0 = now_ms();
    memset((void *)g_arena.tbl, 0, tbl_cap * sizeof(UnifiedDsuSlot));
    double init_ms = now_ms() - t0;

    ParallelWeightedDSU pdsu;
    pdsu.cp = cp; pdsu.r = cp->r;
    pdsu.tbl = g_arena.tbl;
    pdsu.mask = (uint32_t)(tbl_cap - 1u);
    pdsu.pin_b = g_arena.pin_b;
    pdsu.pin_g = g_arena.pin_g;
    atomic_init(&pdsu.pin_count, 0u);

    uint64_t rng = seed ^ 0x9e3779b97f4a7c15ULL;
    uint64_t step_a[16], step_b[16];
    Div step_D[16];
    fast_init_steps(cp, D1, D2, &rng, 16, step_a, step_b, step_D);

    if (T <= 1) {
        uint32_t p = cp->p; uint64_t m = cp->p_barrett; uint64_t r = cp->r;
        uint64_t cur_a[BATCH_B], cur_b[BATCH_B];
        Div cur_D[BATCH_B];
        fast_init_walkers(cp, D1, D2, step_a, step_b, step_D, 15, &rng, cur_a, cur_b, cur_D);

        uint64_t steps = 0, edges = 0, k_found = 0;
        int collapse_type = 0, done = 0;
        int idxs[BATCH_B];
        uint32_t deltas[BATCH_B];
        int32_t sqs[BATCH_B];
        MappedEdgeItem buf[EDGE_BATCH_CAP];
        int blen = 0;
        int bcap = V_theory / 48;
        if (bcap < 16) bcap = 16;
        if (bcap > EDGE_BATCH_CAP) bcap = EDGE_BATCH_CAP;
        UnifiedDsuSlot *tbl = pdsu.tbl;
        uint32_t mask = pdsu.mask;

        while (!done) {
            for (int i = 0; i < BATCH_B; i++) {
                int idx = (int)(xorshift64(&rng) & 15u);
                idxs[i] = idx;
                cur_a[i] = fr_add(cur_a[i], step_a[idx], r);
                cur_b[i] = fr_add(cur_b[i], step_b[idx], r);
            }
            batch_div_add_odd(cur_D, step_D, idxs, cp);
            steps += BATCH_B;

            for (int i = 0; i < BATCH_B; i++) {
                uint32_t u0 = cur_D[i].u0, u1 = cur_D[i].u1;
                uint32_t f4 = fp_add(u0, u0, p); f4 = fp_add(f4, f4, p);
                deltas[i] = fp_sub(fp_mul_b(u1, u1, p, m), f4, p);
            }
            batch_fp_sqrt_3mod4(deltas, sqs, cp);

            for (int i = 0; i < BATCH_B; i++) {
                if (cur_D[i].deg != 2 || sqs[i] < 0) continue;
                uint32_t neg_u1 = fp_neg(cur_D[i].u1, p);
                uint32_t sq = (uint32_t)sqs[i];
                uint32_t x1 = fp_mul_b(fp_add(neg_u1, sq, p), cp->inv2, p, m);
                uint32_t x2 = fp_mul_b(fp_sub(neg_u1, sq, p), cp->inv2, p, m);
                if (x1 == 0 || x2 == 0) continue;
                uint32_t y1 = fp_add(fp_mul_b(cur_D[i].v1, x1, p, m), cur_D[i].v0, p);
                uint32_t y2 = fp_add(fp_mul_b(cur_D[i].v1, x2, p, m), cur_D[i].v0, p);
                if (y1 == 0 || y2 == 0) continue;

                uint32_t x1_bar, x2_bar; uint8_t pow1, pow2;
                canon_orbit_x(x1, cp, &x1_bar, &pow1);
                canon_orbit_x(x2, cp, &x2_bar, &pow2);
                uint8_t c1_code = (y1 > p - y1) ? (uint8_t)(5 + pow1) : pow1;
                uint8_t c2_code = (y2 > p - y2) ? (uint8_t)(5 + pow2) : pow2;

                buf[blen++] = (MappedEdgeItem){
                    x1_bar, x2_bar, xbar_hash(x1_bar, mask), xbar_hash(x2_bar, mask),
                    c1_code, c2_code, cur_a[i], cur_b[i]
                };
                if (blen >= bcap) {
                    int pref_end = blen < 16 ? blen : 16;
                    for (int j = 0; j < pref_end; j++) {
                        __builtin_prefetch(&tbl[buf[j].h1], 1, 1);
                        __builtin_prefetch(&tbl[buf[j].h2], 1, 1);
                    }
                    for (int j = 0; j < blen; j++) {
                        if (j + 16 < blen) {
                            __builtin_prefetch(&tbl[buf[j + 16].h1], 1, 1);
                            __builtin_prefetch(&tbl[buf[j + 16].h2], 1, 1);
                        }
                        uint32_t u_slot = unified_find_or_insert_st(tbl, mask, buf[j].x1_bar, buf[j].h1);
                        uint32_t v_slot = unified_find_or_insert_st(tbl, mask, buf[j].x2_bar, buf[j].h2);
                        edges++;
                        if (pdsu_add_edge_st(&pdsu, u_slot, v_slot,
                                             buf[j].c1_code, buf[j].c2_code,
                                             buf[j].a, buf[j].b, &k_found, &collapse_type)) {
                            if (div_eq(div_mul(k_found, D1, cp), D2)) { done = 1; break; }
                        }
                    }
                    blen = 0;
                    if (done) break;
                }
            }
        }
        double elapsed = now_ms() - t0;
        return (SolveResult){k_found, steps, edges, collapse_type, elapsed, init_ms, 0};
    }

    int batch_cap = V_theory / (48 * T);
    if (batch_cap < 16) batch_cap = 16;
    if (batch_cap > EDGE_BATCH_CAP) batch_cap = EDGE_BATCH_CAP;

    atomic_int solved = 0;
    pthread_mutex_t win_mtx;
    pthread_mutex_init(&win_mtx, NULL);
    uint64_t k_found = 0;
    int collapse_type = 0;

    pthread_t th[16];
    ParallelICWorkerCtx wctx[16];
    for (int t = 0; t < T; t++) {
        wctx[t] = (ParallelICWorkerCtx){
            cp, D1, D2, step_a, step_b, step_D,
            &pdsu, &solved, &win_mtx, &k_found, &collapse_type,
            batch_cap, t, seed, 0, 0
        };
        pthread_create(&th[t], NULL, parallel_ic_worker_fn, &wctx[t]);
    }
    uint64_t total_steps = 0, total_edges = 0;
    for (int t = 0; t < T; t++) {
        pthread_join(th[t], NULL);
        total_steps += wctx[t].local_steps;
        total_edges += wctx[t].local_edges;
    }
    double elapsed = now_ms() - t0;
    pthread_mutex_destroy(&win_mtx);
    return (SolveResult){k_found, total_steps, total_edges, collapse_type, elapsed, init_ms, 0};
}

/* =========================================================================
 * 7. MOTOR 1: Klasik GTTD (2004/153, Math. Comp. 2007) Double-Large-Prime
 *    + F-L-L Graf Birlestirme + Gercek Seyrek C11 Wiedemann mod r
 * ========================================================================= */

typedef struct {
    int col1, col2;
    uint64_t val1, val2;
    uint64_t a, b;
} GttdRow;

static void spmv_AT_D(
    int n, const GttdRow *rows, const int *row_idx, const uint64_t *D_diag,
    const uint64_t *x, uint64_t *y, uint64_t r
) {
    memset(y, 0, (size_t)n * sizeof(uint64_t));
    for (int i = 0; i < n; i++) {
        uint64_t xi = fr_mul(D_diag[i], x[i], r);
        if (xi == 0) continue;
        const GttdRow *rw = &rows[row_idx[i]];
        if (rw->col1 >= 0) y[rw->col1] = fr_add(y[rw->col1], fr_mul(rw->val1, xi, r), r);
        if (rw->col2 >= 0) y[rw->col2] = fr_add(y[rw->col2], fr_mul(rw->val2, xi, r), r);
    }
}

static int berlekamp_massey_mod_r(const uint64_t *s, int N, uint64_t r, uint64_t *C_out) {
    uint64_t *C = (uint64_t *)calloc((size_t)(N + 2), sizeof(uint64_t));
    uint64_t *B = (uint64_t *)calloc((size_t)(N + 2), sizeof(uint64_t));
    uint64_t *T = (uint64_t *)calloc((size_t)(N + 2), sizeof(uint64_t));
    C[0] = 1; B[0] = 1;
    int L = 0, m = 1; uint64_t b = 1;

    for (int n = 0; n < N; n++) {
        uint64_t d = s[n];
        for (int i = 1; i <= L; i++) d = fr_add(d, fr_mul(C[i], s[n - i], r), r);
        if (d == 0) { m++; }
        else {
            memcpy(T, C, (size_t)(N + 1) * sizeof(uint64_t));
            uint64_t coef = fr_mul(d, fr_inv(b, r), r);
            for (int i = 0; i <= N - m; i++)
                if (B[i] != 0) C[i + m] = fr_sub(C[i + m], fr_mul(coef, B[i], r), r);
            if (2 * L <= n) {
                L = n + 1 - L;
                memcpy(B, T, (size_t)(N + 1) * sizeof(uint64_t));
                b = d; m = 1;
            } else m++;
        }
    }
    memcpy(C_out, C, (size_t)(L + 1) * sizeof(uint64_t));
    free(C); free(B); free(T);
    return L;
}

static int wiedemann_solve_dlog(
    const GttdRow *all_rows, int num_rows, int num_cols,
    const CurveParams *cp, Div D1, Div D2, uint64_t seed,
    uint64_t *k_out
) {
    uint64_t r = cp->r;
    int *col_map = (int *)malloc((size_t)num_cols * sizeof(int));
    for (int c = 0; c < num_cols; c++) col_map[c] = -1;
    int S_act = 0;
    for (int i = 0; i < num_rows; i++) {
        if (all_rows[i].col1 >= 0 && col_map[all_rows[i].col1] < 0) col_map[all_rows[i].col1] = S_act++;
        if (all_rows[i].col2 >= 0 && col_map[all_rows[i].col2] < 0) col_map[all_rows[i].col2] = S_act++;
    }
    GttdRow *rows = (GttdRow *)malloc((size_t)num_rows * sizeof(GttdRow));
    for (int i = 0; i < num_rows; i++) {
        rows[i] = all_rows[i];
        if (rows[i].col1 >= 0) rows[i].col1 = col_map[rows[i].col1];
        if (rows[i].col2 >= 0) rows[i].col2 = col_map[rows[i].col2];
    }
    free(col_map);

    if (num_rows <= S_act) { free(rows); return 0; }
    int n = S_act + 1;

    int *row_idx     = (int *)malloc((size_t)n * sizeof(int));
    uint64_t *D_diag = (uint64_t *)malloc((size_t)n * sizeof(uint64_t));
    uint64_t *u_vec  = (uint64_t *)malloc((size_t)n * sizeof(uint64_t));
    uint64_t *v_vec  = (uint64_t *)malloc((size_t)n * sizeof(uint64_t));
    uint64_t *cur    = (uint64_t *)malloc((size_t)n * sizeof(uint64_t));
    uint64_t *nxt    = (uint64_t *)malloc((size_t)n * sizeof(uint64_t));
    uint64_t *w_vec  = (uint64_t *)malloc((size_t)n * sizeof(uint64_t));
    uint64_t *seq    = (uint64_t *)malloc((size_t)(2 * n) * sizeof(uint64_t));
    uint64_t *C_poly = (uint64_t *)malloc((size_t)(2 * n + 2) * sizeof(uint64_t));

    uint64_t rng = seed ^ 0xdeadbeefcafebabeULL;
    int solved = 0;

    for (int attempt = 0; attempt < 8 && !solved; attempt++) {
        for (int i = 0; i < n; i++) row_idx[i] = (i + attempt) % num_rows;
        for (int i = 0; i < n; i++) {
            D_diag[i] = 1 + (xorshift64(&rng) % (r - 1));
            u_vec[i]  = 1 + (xorshift64(&rng) % (r - 1));
            v_vec[i]  = 1 + (xorshift64(&rng) % (r - 1));
        }
        memcpy(cur, v_vec, (size_t)n * sizeof(uint64_t));
        for (int k = 0; k < 2 * n; k++) {
            uint64_t dot = 0;
            for (int i = 0; i < n; i++) dot = fr_add(dot, fr_mul(u_vec[i], cur[i], r), r);
            seq[k] = dot;
            if (k + 1 < 2 * n) {
                spmv_AT_D(n, rows, row_idx, D_diag, cur, nxt, r);
                memcpy(cur, nxt, (size_t)n * sizeof(uint64_t));
            }
        }
        int L = berlekamp_massey_mod_r(seq, 2 * n, r, C_poly);
        int d_nz = L;
        while (d_nz > 0 && C_poly[d_nz] == 0) d_nz--;
        if (d_nz == L) continue;

        memset(w_vec, 0, (size_t)n * sizeof(uint64_t));
        memcpy(cur, v_vec, (size_t)n * sizeof(uint64_t));
        for (int j = 0; j <= d_nz; j++) {
            uint64_t cj = C_poly[d_nz - j];
            if (cj != 0)
                for (int i = 0; i < n; i++) w_vec[i] = fr_add(w_vec[i], fr_mul(cj, cur[i], r), r);
            if (j < d_nz) {
                spmv_AT_D(n, rows, row_idx, D_diag, cur, nxt, r);
                memcpy(cur, nxt, (size_t)n * sizeof(uint64_t));
            }
        }
        int found_ker = 0;
        for (int step = 0; step <= L - d_nz + 2; step++) {
            int nz = 0; for (int i = 0; i < n; i++) if (w_vec[i] != 0) { nz = 1; break; }
            if (!nz) break;
            spmv_AT_D(n, rows, row_idx, D_diag, w_vec, nxt, r);
            int nxt_nz = 0; for (int i = 0; i < n; i++) if (nxt[i] != 0) { nxt_nz = 1; break; }
            if (!nxt_nz) { found_ker = 1; break; }
            memcpy(w_vec, nxt, (size_t)n * sizeof(uint64_t));
        }
        if (!found_ker) continue;

        uint64_t A_tot = 0, B_tot = 0;
        for (int i = 0; i < n; i++) {
            uint64_t wi = fr_mul(D_diag[i], w_vec[i], r);
            if (wi == 0) continue;
            const GttdRow *rw = &rows[row_idx[i]];
            A_tot = fr_add(A_tot, fr_mul(wi, rw->a, r), r);
            B_tot = fr_add(B_tot, fr_mul(wi, rw->b, r), r);
        }
        if (B_tot != 0) {
            uint64_t cand = fr_mul(fr_neg(A_tot, r), fr_inv(B_tot, r), r);
            if (div_eq(div_mul(cand, D1, cp), D2)) { *k_out = cand; solved = 1; }
        }
    }

    free(rows); free(row_idx); free(D_diag); free(u_vec); free(v_vec);
    free(cur); free(nxt); free(w_vec); free(seq); free(C_poly);
    return solved;
}

typedef struct {
    const CurveParams *cp;
    uint64_t r;
    int L_max;
    int32_t *parent, *size, *root_fcol;
    uint8_t *alpha_code, *rooted;
    uint64_t *beta, *gamma, *root_fcoef, *root_b, *root_g;
} GttdLargeDSU;

static void gdsu_init(GttdLargeDSU *g, int L_max, const CurveParams *cp) {
    g->cp = cp; g->r = cp->r; g->L_max = L_max;
    g->parent     = (int32_t  *)malloc((size_t)L_max * sizeof(int32_t));
    g->size       = (int32_t  *)malloc((size_t)L_max * sizeof(int32_t));
    g->alpha_code = (uint8_t  *)calloc((size_t)L_max, sizeof(uint8_t));
    g->beta       = (uint64_t *)calloc((size_t)L_max, sizeof(uint64_t));
    g->gamma      = (uint64_t *)calloc((size_t)L_max, sizeof(uint64_t));
    g->rooted     = (uint8_t  *)calloc((size_t)L_max, sizeof(uint8_t));
    g->root_fcol  = (int32_t  *)malloc((size_t)L_max * sizeof(int32_t));
    g->root_fcoef = (uint64_t *)calloc((size_t)L_max, sizeof(uint64_t));
    g->root_b     = (uint64_t *)calloc((size_t)L_max, sizeof(uint64_t));
    g->root_g     = (uint64_t *)calloc((size_t)L_max, sizeof(uint64_t));
    for (int i = 0; i < L_max; i++) { g->parent[i] = i; g->size[i] = 1; g->root_fcol[i] = -1; }
}
static void gdsu_free(GttdLargeDSU *g) {
    free(g->parent); free(g->size); free(g->alpha_code);
    free(g->beta); free(g->gamma); free(g->rooted);
    free(g->root_fcol); free(g->root_fcoef); free(g->root_b); free(g->root_g);
}
static int gdsu_find(GttdLargeDSU *g, int x) {
    int p = g->parent[x]; if (p == x) return x;
    int root = gdsu_find(g, p);
    uint64_t r = g->r; const CurveParams *cp = g->cp;
    uint8_t ac = g->alpha_code[x]; uint64_t ax = cp->mu_signed[ac];
    g->beta[x]  = fr_add(fr_mul(ax, g->beta[p], r), g->beta[x], r);
    g->gamma[x] = fr_add(fr_mul(ax, g->gamma[p], r), g->gamma[x], r);
    g->alpha_code[x] = cp->mu_mul[ac][g->alpha_code[p]];
    g->parent[x] = root;
    return root;
}
static inline void emit_gttd_row(
    GttdRow *rows, int *nrows, int cap,
    int f1, uint64_t v1, int f2, uint64_t v2,
    uint64_t a, uint64_t b, uint64_t r
) {
    if (*nrows >= cap) return;
    if (f1 >= 0 && f1 == f2) { v1 = fr_add(v1, v2, r); f2 = -1; v2 = 0; }
    if (f1 >= 0 && v1 == 0) f1 = -1;
    if (f2 >= 0 && v2 == 0) f2 = -1;
    if (f1 < 0 && f2 >= 0) { f1 = f2; v1 = v2; f2 = -1; v2 = 0; }
    if (f1 < 0 && f2 < 0 && a == 0 && b == 0) return;
    rows[(*nrows)++] = (GttdRow){f1, f2, v1, v2, a, b};
}

static SolveResult solve_gttd_2007(
    const CurveParams *cp, Div D1, Div D2, uint64_t seed, int S_target,
    int *full_rels_out, double *rel_ms_out, double *wied_ms_out
) {
    double t0 = now_ms();
    uint32_t p = cp->p; uint64_t m = cp->p_barrett; uint64_t r = cp->r;
    uint64_t rng = seed ^ 0x243f6a8885a308d3ULL;

    int V_theory = (int)((double)p / 10.0 + 0.5);
    int V_max = (int)(((double)p + 1.0 + 4.0 * sqrt((double)p)) / 10.0) + 128;
    int S = S_target;
    if (S < 24) S = 24;
    if (S > V_theory / 2) S = V_theory / 2;

    int32_t *small_id = (int32_t *)malloc((size_t)p * sizeof(int32_t));
    int32_t *large_id = (int32_t *)malloc((size_t)p * sizeof(int32_t));
    memset(small_id, 0xFF, (size_t)p * sizeof(int32_t));
    memset(large_id, 0xFF, (size_t)p * sizeof(int32_t));
    int small_seen = 0, large_seen = 0, S_cap = S + 64;

    GttdLargeDSU gdsu; gdsu_init(&gdsu, V_max + 64, cp);
    int row_cap = S_cap + 64, nrows = 0, target_rows = S + 6;
    GttdRow *rows = (GttdRow *)malloc((size_t)row_cap * sizeof(GttdRow));

    uint64_t step_a[16], step_b[16]; Div step_D[16];
    fast_init_steps(cp, D1, D2, &rng, 16, step_a, step_b, step_D);
    uint64_t cur_a[BATCH_B], cur_b[BATCH_B]; Div cur_D[BATCH_B];
    fast_init_walkers(cp, D1, D2, step_a, step_b, step_D, 15, &rng, cur_a, cur_b, cur_D);

    uint64_t steps = 0, edges = 0;
    int idxs[BATCH_B]; uint32_t deltas[BATCH_B]; int32_t sqs[BATCH_B];

    while (nrows < target_rows || nrows <= small_seen + 4) {
        for (int i = 0; i < BATCH_B; i++) {
            int idx = (int)(xorshift64(&rng) & 15u); idxs[i] = idx;
            cur_a[i] = fr_add(cur_a[i], step_a[idx], r);
            cur_b[i] = fr_add(cur_b[i], step_b[idx], r);
        }
        batch_div_add_odd(cur_D, step_D, idxs, cp);
        steps += BATCH_B;
        for (int i = 0; i < BATCH_B; i++) {
            uint32_t u0 = cur_D[i].u0, u1 = cur_D[i].u1;
            uint32_t f4 = fp_add(u0, u0, p); f4 = fp_add(f4, f4, p);
            deltas[i] = fp_sub(fp_mul_b(u1, u1, p, m), f4, p);
        }
        batch_fp_sqrt_3mod4(deltas, sqs, cp);

        for (int i = 0; i < BATCH_B; i++) {
            if (cur_D[i].deg != 2 || sqs[i] < 0) continue;
            uint32_t neg_u1 = fp_neg(cur_D[i].u1, p), sq = (uint32_t)sqs[i];
            uint32_t x1 = fp_mul_b(fp_add(neg_u1, sq, p), cp->inv2, p, m);
            uint32_t x2 = fp_mul_b(fp_sub(neg_u1, sq, p), cp->inv2, p, m);
            if (x1 == 0 || x2 == 0) continue;
            uint32_t y1 = fp_add(fp_mul_b(cur_D[i].v1, x1, p, m), cur_D[i].v0, p);
            uint32_t y2 = fp_add(fp_mul_b(cur_D[i].v1, x2, p, m), cur_D[i].v0, p);
            if (y1 == 0 || y2 == 0) continue;

            uint32_t x1_bar, x2_bar; uint8_t pow1, pow2;
            canon_orbit_x(x1, cp, &x1_bar, &pow1);
            canon_orbit_x(x2, cp, &x2_bar, &pow2);
            uint8_t c1_code = (y1 > p - y1) ? (uint8_t)(5 + pow1) : pow1;
            uint8_t c2_code = (y2 > p - y2) ? (uint8_t)(5 + pow2) : pow2;
            uint64_t c1 = cp->mu_signed[c1_code], c2 = cp->mu_signed[c2_code];
            uint64_t ea = cur_a[i], eb = cur_b[i];

            int is_s1 = (((uint64_t)x1_bar * 2654435761ULL) >> 24) % (uint64_t)V_theory < (uint64_t)S;
            int is_s2 = (((uint64_t)x2_bar * 2654435761ULL) >> 24) % (uint64_t)V_theory < (uint64_t)S;
            if (is_s1 && small_id[x1_bar] < 0 && small_seen >= S_cap) is_s1 = 0;
            if (is_s2 && small_id[x2_bar] < 0 && small_seen >= S_cap) is_s2 = 0;

            int id1, id2;
            if (is_s1) { if (small_id[x1_bar] < 0) small_id[x1_bar] = small_seen++; id1 = small_id[x1_bar]; }
            else       { if (large_id[x1_bar] < 0) large_id[x1_bar] = large_seen++; id1 = large_id[x1_bar]; }
            if (is_s2) { if (small_id[x2_bar] < 0) small_id[x2_bar] = small_seen++; id2 = small_id[x2_bar]; }
            else       { if (large_id[x2_bar] < 0) large_id[x2_bar] = large_seen++; id2 = large_id[x2_bar]; }
            edges++;

            if (is_s1 && is_s2) {
                emit_gttd_row(rows, &nrows, row_cap, id1, c1, id2, c2, ea, eb, r);
            } else if (is_s1 || is_s2) {
                int fcol = is_s1 ? id1 : id2, lnode = is_s1 ? id2 : id1;
                uint64_t cf = is_s1 ? c1 : c2;
                uint8_t cl_code = is_s1 ? c2_code : c1_code;
                uint64_t cl = cp->mu_signed[cl_code];
                int rl = gdsu_find(&gdsu, lnode);
                uint8_t alc = gdsu.alpha_code[lnode];
                uint64_t al = cp->mu_signed[alc], bl = gdsu.beta[lnode], gl = gdsu.gamma[lnode];
                if (!gdsu.rooted[rl]) {
                    uint64_t inv_d = cp->mu_signed[cp->mu_inv[cp->mu_mul[cl_code][alc]]];
                    gdsu.rooted[rl] = 1; gdsu.root_fcol[rl] = fcol;
                    gdsu.root_fcoef[rl] = fr_mul(fr_neg(cf, r), inv_d, r);
                    gdsu.root_b[rl] = fr_mul(fr_sub(ea, fr_mul(cl, bl, r), r), inv_d, r);
                    gdsu.root_g[rl] = fr_mul(fr_sub(eb, fr_mul(cl, gl, r), r), inv_d, r);
                } else {
                    uint64_t ca = fr_mul(cl, al, r);
                    int rf = gdsu.root_fcol[rl];
                    uint64_t rf_coef = (rf >= 0) ? fr_mul(ca, gdsu.root_fcoef[rl], r) : 0;
                    uint64_t lhs_b = fr_add(fr_mul(ca, gdsu.root_b[rl], r), fr_mul(cl, bl, r), r);
                    uint64_t lhs_g = fr_add(fr_mul(ca, gdsu.root_g[rl], r), fr_mul(cl, gl, r), r);
                    emit_gttd_row(rows, &nrows, row_cap, fcol, cf, rf, rf_coef,
                                  fr_sub(ea, lhs_b, r), fr_sub(eb, lhs_g, r), r);
                }
            } else {
                int u = id1, v = id2;
                int ru = gdsu_find(&gdsu, u), rv = gdsu_find(&gdsu, v);
                uint8_t auc = gdsu.alpha_code[u], avc = gdsu.alpha_code[v];
                uint64_t au = cp->mu_signed[auc], av = cp->mu_signed[avc];
                uint64_t bu = gdsu.beta[u], gu = gdsu.gamma[u], bv = gdsu.beta[v], gv = gdsu.gamma[v];
                if (ru == rv) {
                    uint64_t A = fr_add(fr_mul(c1, au, r), fr_mul(c2, av, r), r);
                    uint64_t B = fr_sub(ea, fr_add(fr_mul(c1, bu, r), fr_mul(c2, bv, r), r), r);
                    uint64_t C = fr_sub(eb, fr_add(fr_mul(c1, gu, r), fr_mul(c2, gv, r), r), r);
                    if (A == 0) emit_gttd_row(rows, &nrows, row_cap, -1, 0, -1, 0, B, C, r);
                    else if (!gdsu.rooted[ru]) {
                        uint64_t invA = fr_inv(A, r);
                        gdsu.rooted[ru] = 1; gdsu.root_fcol[ru] = -1; gdsu.root_fcoef[ru] = 0;
                        gdsu.root_b[ru] = fr_mul(B, invA, r); gdsu.root_g[ru] = fr_mul(C, invA, r);
                    } else {
                        int rf = gdsu.root_fcol[ru];
                        uint64_t rf_coef = (rf >= 0) ? fr_mul(A, gdsu.root_fcoef[ru], r) : 0;
                        emit_gttd_row(rows, &nrows, row_cap, rf, rf_coef, -1, 0,
                                      fr_sub(B, fr_mul(A, gdsu.root_b[ru], r), r),
                                      fr_sub(C, fr_mul(A, gdsu.root_g[ru], r), r), r);
                    }
                } else if (gdsu.rooted[ru] && gdsu.rooted[rv]) {
                    uint64_t cu = fr_mul(c1, au, r), cv = fr_mul(c2, av, r);
                    int f1 = gdsu.root_fcol[ru], f2 = gdsu.root_fcol[rv];
                    uint64_t v1 = (f1 >= 0) ? fr_mul(cu, gdsu.root_fcoef[ru], r) : 0;
                    uint64_t v2 = (f2 >= 0) ? fr_mul(cv, gdsu.root_fcoef[rv], r) : 0;
                    uint64_t lhs_b = fr_add(
                        fr_add(fr_mul(cu, gdsu.root_b[ru], r), fr_mul(c1, bu, r), r),
                        fr_add(fr_mul(cv, gdsu.root_b[rv], r), fr_mul(c2, bv, r), r), r);
                    uint64_t lhs_g = fr_add(
                        fr_add(fr_mul(cu, gdsu.root_g[ru], r), fr_mul(c1, gu, r), r),
                        fr_add(fr_mul(cv, gdsu.root_g[rv], r), fr_mul(c2, gv, r), r), r);
                    emit_gttd_row(rows, &nrows, row_cap, f1, v1, f2, v2,
                                  fr_sub(ea, lhs_b, r), fr_sub(eb, lhs_g, r), r);
                } else {
                    if (gdsu.rooted[rv] || (!gdsu.rooted[ru] && gdsu.size[rv] > gdsu.size[ru])) {
                        int ti = ru; ru = rv; rv = ti;
                        uint8_t tc = c1_code; c1_code = c2_code; c2_code = tc;
                        tc = auc; auc = avc; avc = tc;
                        uint64_t tu = c1; c1 = c2; c2 = tu;
                        tu = bu; bu = bv; bv = tu; tu = gu; gu = gv; gv = tu;
                    }
                    uint8_t inv_dc = cp->mu_inv[cp->mu_mul[c2_code][avc]];
                    uint64_t inv_dv = cp->mu_signed[inv_dc];
                    uint8_t num_ac = cp->mu_neg[cp->mu_mul[c1_code][auc]];
                    uint64_t num_b = fr_sub(ea, fr_add(fr_mul(c1, bu, r), fr_mul(c2, bv, r), r), r);
                    uint64_t num_g = fr_sub(eb, fr_add(fr_mul(c1, gu, r), fr_mul(c2, gv, r), r), r);
                    gdsu.parent[rv] = ru; gdsu.size[ru] += gdsu.size[rv];
                    gdsu.alpha_code[rv] = cp->mu_mul[num_ac][inv_dc];
                    gdsu.beta[rv] = fr_mul(num_b, inv_dv, r);
                    gdsu.gamma[rv] = fr_mul(num_g, inv_dv, r);
                }
            }
            if (nrows >= target_rows && nrows > small_seen + 4) break;
        }
    }

    double t_rel_end = now_ms();
    uint64_t k_found = 0;
    int ok = wiedemann_solve_dlog(rows, nrows, small_seen, cp, D1, D2, seed, &k_found);
    double t_end = now_ms();
    if (!ok) { fprintf(stderr, "GTTD Wiedemann cozum bulamadi!\n"); exit(1); }

    *full_rels_out = nrows; *rel_ms_out = t_rel_end - t0; *wied_ms_out = t_end - t_rel_end;
    free(small_id); free(large_id); free(rows); gdsu_free(&gdsu);
    return (SolveResult){k_found, steps, edges, 0, t_end - t0, t_end - t_rel_end, S};
}

/* =========================================================================
 * 8. MOTOR 3: Adil Batch-Inversion (B=32) + Sharded-DP mu_10-Pollard Rho
 * ========================================================================= */

static inline Div div_canon_mu10(Div d, const CurveParams *cp, int *j_out, int *sign_out) {
    uint32_t p = cp->p; uint64_t m = cp->p_barrett;
    if (__builtin_expect(d.deg != 2, 0)) {
        *j_out = 0;
        if (d.deg == 1 && d.v0 > p - d.v0) { d.v0 = p - d.v0; *sign_out = -1; }
        else *sign_out = 1;
        return d;
    }
    int best_j = 0; Div out = d;
    if (__builtin_expect(d.u1 != 0, 1)) {
        uint32_t best_u1 = d.u1;
        for (int j = 1; j < 5; j++) {
            uint32_t cand = fp_mul_b(d.u1, cp->zeta_pow[j], p, m);
            if (cand < best_u1) { best_u1 = cand; best_j = j; }
        }
    } else if (d.u0 != 0) {
        uint32_t best_u0 = d.u0;
        for (int j = 1; j < 5; j++) {
            uint32_t cand = fp_mul_b(d.u0, cp->zeta_pow[(2 * j) % 5], p, m);
            if (cand < best_u0) { best_u0 = cand; best_j = j; }
        }
    }
    if (best_j != 0) {
        out.u1 = fp_mul_b(d.u1, cp->zeta_pow[best_j], p, m);
        out.u0 = fp_mul_b(d.u0, cp->zeta_pow[(2 * best_j) % 5], p, m);
        out.v1 = fp_mul_b(d.v1, cp->zeta_pow[5 - best_j], p, m);
        out.v0 = d.v0;
    }
    int sgn = 1;
    if (__builtin_expect(out.v1 != 0, 1)) {
        if (out.v1 > p - out.v1) { out.v1 = p - out.v1; out.v0 = fp_neg(out.v0, p); sgn = -1; }
    } else if (out.v0 > p - out.v0) {
        out.v0 = p - out.v0; sgn = -1;
    }
    *j_out = best_j; *sign_out = sgn;
    return out;
}

typedef struct { uint64_t key_hi, key_lo, a, b; uint8_t used; } DPEntry;

typedef struct {
    const CurveParams *cp;
    Div D1, D2;
    const uint64_t *step_a, *step_b;
    const Div *step_D;
    DPEntry *tbl;
    size_t stripe_size, stripe_mask;
    uint32_t dp_mask;
    uint64_t max_run;
    pthread_mutex_t *stripe_mtx;
    atomic_int *solved;
    uint64_t *k_found;
    int tid;
    uint64_t seed;
    uint64_t local_steps, local_dps;
} BatchRhoWorkerCtx;

static inline void canon_apply(const CurveParams *cp, Div *D, uint64_t *a, uint64_t *b) {
    int j_s = 0, sgn = 1;
    *D = div_canon_mu10(*D, cp, &j_s, &sgn);
    if (j_s != 0) {
        *a = fr_mul_fast(*a, cp->mu_pow[j_s], cp->r, cp->inv_r_dbl);
        *b = fr_mul_fast(*b, cp->mu_pow[j_s], cp->r, cp->inv_r_dbl);
    }
    if (sgn < 0)  { *a = fr_neg(*a, cp->r); *b = fr_neg(*b, cp->r); }
}

static void reset_rho_walker(
    const CurveParams *cp, const uint64_t *sa, const uint64_t *sb, const Div *sD,
    uint64_t *rng, Div *d_out, uint64_t *a_out, uint64_t *b_out
) {
    int i1 = (int)(xorshift64(rng) & 63u), i2 = (int)(xorshift64(rng) & 63u);
    *a_out = fr_add(*a_out, fr_add(sa[i1], sa[i2], cp->r), cp->r);
    *b_out = fr_add(*b_out, fr_add(sb[i1], sb[i2], cp->r), cp->r);
    *d_out = div_add_single(div_add_single(*d_out, sD[i1], cp), sD[i2], cp);
    canon_apply(cp, d_out, a_out, b_out);
}

static void *batch_rho_worker_fn(void *arg_void) {
#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
    BatchRhoWorkerCtx *w = (BatchRhoWorkerCtx *)arg_void;
    const CurveParams *cp = w->cp;
    uint64_t r = cp->r;
    uint64_t rng = w->seed ^ (0x517cc1b727220a95ULL * (uint64_t)(w->tid + 1));

    Div cur_D[BATCH_B];
    uint64_t cur_a[BATCH_B], cur_b[BATCH_B], run_len[BATCH_B];
    uint64_t hist[BATCH_B][8];
    int hist_len[BATCH_B], idxs[BATCH_B];

    fast_init_walkers(cp, w->D1, w->D2, w->step_a, w->step_b, w->step_D, 63, &rng, cur_a, cur_b, cur_D);
    for (int i = 0; i < BATCH_B; i++) {
        canon_apply(cp, &cur_D[i], &cur_a[i], &cur_b[i]);
        run_len[i] = 0; hist_len[i] = 0; memset(hist[i], 0, sizeof(hist[i]));
    }

    uint64_t steps = 0, dps = 0, max_run = w->max_run;
    uint32_t dp_mask = w->dp_mask;

    while (!atomic_load_explicit(w->solved, memory_order_relaxed)) {
        for (int i = 0; i < BATCH_B; i++) {
            uint32_t idx = (cur_D[i].u0 ^ (cur_D[i].u1 * 2654435761u) ^ (cur_D[i].v0 * 2246822519u)) & 63u;
            idxs[i] = (int)idx;
            cur_a[i] = fr_add(cur_a[i], w->step_a[idx], r);
            cur_b[i] = fr_add(cur_b[i], w->step_b[idx], r);
        }
        batch_div_add_odd(cur_D, w->step_D, idxs, cp);
        steps += BATCH_B;

        for (int i = 0; i < BATCH_B; i++) {
            canon_apply(cp, &cur_D[i], &cur_a[i], &cur_b[i]);
            run_len[i]++;
            uint64_t sig = ((uint64_t)cur_D[i].u1 << 32) | cur_D[i].u0;
            int is_sc = 0, lim = hist_len[i] < 8 ? hist_len[i] : 8;
            for (int hi = 0; hi < lim; hi++) if (hist[i][hi] == sig) { is_sc = 1; break; }
            hist[i][hist_len[i] & 7] = sig; hist_len[i]++;

            if (__builtin_expect(is_sc, 0)) {
                cur_D[i] = div_add_single(cur_D[i], cur_D[i], cp);
                cur_a[i] = fr_add(cur_a[i], cur_a[i], r);
                cur_b[i] = fr_add(cur_b[i], cur_b[i], r);
                canon_apply(cp, &cur_D[i], &cur_a[i], &cur_b[i]);
                steps++; hist_len[i] = 0; continue;
            }
            if (__builtin_expect(run_len[i] > max_run, 0)) {
                reset_rho_walker(cp, w->step_a, w->step_b, w->step_D, &rng, &cur_D[i], &cur_a[i], &cur_b[i]);
                run_len[i] = 0; hist_len[i] = 0; continue;
            }
            if ((cur_D[i].u0 & dp_mask) == 0u && cur_D[i].deg == 2) {
                run_len[i] = 0; hist_len[i] = 0; dps++;
                uint64_t kh = sig, kl = ((uint64_t)cur_D[i].v1 << 32) | cur_D[i].v0;
                uint64_t h = (kh * 11400714819323198485ULL) ^ (kl * 14029467366897019727ULL);
                size_t stripe = (size_t)((h >> 58) & (DP_STRIPES - 1));
                size_t local_slot = (size_t)(h ^ (h >> 32)) & w->stripe_mask;
                DPEntry *base = w->tbl + stripe * w->stripe_size;

                int found_now = 0, reset_walk = 0;
                if (w->stripe_mtx) pthread_mutex_lock(&w->stripe_mtx[stripe]);
                if (!atomic_load_explicit(w->solved, memory_order_relaxed)) {
                    while (base[local_slot].used) {
                        if (base[local_slot].key_hi == kh && base[local_slot].key_lo == kl) {
                            uint64_t db = fr_sub(cur_b[i], base[local_slot].b, r);
                            if (db != 0) {
                                uint64_t da = fr_sub(base[local_slot].a, cur_a[i], r);
                                uint64_t cand = fr_mul(da, fr_inv(db, r), r);
                                if (div_eq(div_mul(cand, w->D1, cp), w->D2)) {
                                    *w->k_found = cand;
                                    atomic_store_explicit(w->solved, 1, memory_order_release);
                                    found_now = 1; break;
                                }
                            }
                            reset_walk = 1; break;
                        }
                        local_slot = (local_slot + 1) & w->stripe_mask;
                    }
                    if (!found_now && !reset_walk) {
                        base[local_slot].used = 1;
                        base[local_slot].key_hi = kh; base[local_slot].key_lo = kl;
                        base[local_slot].a = cur_a[i]; base[local_slot].b = cur_b[i];
                    }
                }
                if (w->stripe_mtx) pthread_mutex_unlock(&w->stripe_mtx[stripe]);
                if (found_now) break;
                if (reset_walk) reset_rho_walker(cp, w->step_a, w->step_b, w->step_D, &rng, &cur_D[i], &cur_a[i], &cur_b[i]);
            }
        }
    }

    w->local_steps = steps; w->local_dps = dps;
    return NULL;
}

static DPEntry *g_rho_tbl = NULL;
static size_t g_rho_tbl_cap = 0;

static SolveResult solve_pollard_rho_batch(
    const CurveParams *cp, Div D1, Div D2, uint64_t seed, int num_threads
) {
    int T = num_threads < 1 ? 1 : (num_threads > 16 ? 16 : num_threads);
    double exp_steps = sqrt(M_PI * (double)cp->r / 20.0);
    int total_walkers = T * BATCH_B;
    uint32_t dp_step = 1u;
    while ((double)(dp_step * 2u) <= exp_steps / (28.0 * (double)total_walkers) && dp_step < 256u) dp_step <<= 1;
    uint32_t dp_mask = dp_step - 1u;

    size_t stripe_size = 256;
    double exp_dps = exp_steps / (double)dp_step;
    while ((double)(stripe_size * DP_STRIPES) < 10.0 * exp_dps + 4096.0) stripe_size <<= 1;
    size_t need_entries = stripe_size * DP_STRIPES;
    if (g_rho_tbl_cap < need_entries) {
        free(g_rho_tbl);
        g_rho_tbl = (DPEntry *)malloc(need_entries * sizeof(DPEntry));
        g_rho_tbl_cap = need_entries;
        memset(g_rho_tbl, 0, need_entries * sizeof(DPEntry));
    }

    double t0 = now_ms();
    /* Adil olarak Rho tablosu da ayni sekilde her denemede sifirlanir (0 kernel page-fault) */
    memset(g_rho_tbl, 0, need_entries * sizeof(DPEntry));

    uint64_t rng = seed ^ 0x517cc1b727220a95ULL;
    uint64_t step_a[64], step_b[64]; Div step_D[64];
    fast_init_steps(cp, D1, D2, &rng, 64, step_a, step_b, step_D);

    atomic_int solved = 0;
    uint64_t k_found = 0;
    uint64_t max_run = 24ULL * (uint64_t)dp_step;
    if (max_run < 64) max_run = 64;

    uint64_t total_steps = 0, total_dps = 0;
    if (T == 1) {
        BatchRhoWorkerCtx w = {
            cp, D1, D2, step_a, step_b, step_D,
            g_rho_tbl, stripe_size, stripe_size - 1, dp_mask, max_run,
            NULL, &solved, &k_found, 0, seed, 0, 0
        };
        batch_rho_worker_fn(&w);
        total_steps = w.local_steps; total_dps = w.local_dps;
    } else {
        pthread_mutex_t stripe_mtx[DP_STRIPES];
        for (int s = 0; s < DP_STRIPES; s++) pthread_mutex_init(&stripe_mtx[s], NULL);
        pthread_t th[16];
        BatchRhoWorkerCtx wctx[16];
        for (int t = 0; t < T; t++) {
            wctx[t] = (BatchRhoWorkerCtx){
                cp, D1, D2, step_a, step_b, step_D,
                g_rho_tbl, stripe_size, stripe_size - 1, dp_mask, max_run,
                stripe_mtx, &solved, &k_found, t, seed, 0, 0
            };
            pthread_create(&th[t], NULL, batch_rho_worker_fn, &wctx[t]);
        }
        for (int t = 0; t < T; t++) {
            pthread_join(th[t], NULL);
            total_steps += wctx[t].local_steps;
            total_dps += wctx[t].local_dps;
        }
        for (int s = 0; s < DP_STRIPES; s++) pthread_mutex_destroy(&stripe_mtx[s]);
    }

    double elapsed = now_ms() - t0;
    return (SolveResult){k_found, total_steps, total_dps, 0, elapsed, 0.0, (int)dp_step};
}

/* =========================================================================
 * 9. Benchmark Yapilari ve JSON Raporlama
 * ========================================================================= */

typedef struct {
    CurveParams cp; Div G; int trials, V, gttd_S, gttd_S_v23;
    double gttd_avg_steps, gttd_avg_edges, gttd_edges_over_V, gttd_avg_full_rels;
    double gttd_avg_rel_ms, gttd_avg_wied_ms, gttd_avg_total_ms;
    double gttd23_avg_steps, gttd23_avg_rel_ms, gttd23_avg_wied_ms, gttd23_avg_total_ms;
    double bic_avg_steps, bic_avg_edges, bic_edges_over_V, bic_avg_init_ms, bic_avg_total_ms;
    double rho_avg_steps, rho_theo_steps, rho_avg_ms;
    double speedup_bic_vs_gttd_steps, speedup_bic_vs_gttd_ms, speedup_bic_vs_gttd23_ms;
    double speedup_bic_vs_rho_steps, speedup_bic_vs_rho_ms;
    int verified; char sample_tag[128];
    uint64_t sample_k_gttd, sample_k_bic, sample_k_rho; Div sample_D2;
} ThreeWayRow;

typedef struct {
    CurveParams cp; Div G; int threads, trials, V;
    double bic_avg_steps, bic_avg_edges, bic_edges_over_V;
    double bic_avg_init_ms, bic_avg_solve_ms, bic_avg_total_ms;
    double rho_avg_steps, rho_theo_steps, rho_avg_ms;
    double step_ratio, wallclock_speedup_solve, wallclock_speedup_total;
    int collapse_counts[4], verified; char sample_tag[128];
    uint64_t sample_k_bic, sample_k_rho; Div sample_D2;
} TwoWayRow;

static ThreeWayRow run_three_way_benchmark(CurveParams cp, int trials) {
    Div G = find_generator_and_init_mu(&cp);
    ThreeWayRow row; memset(&row, 0, sizeof(row));
    row.cp = cp; row.G = G; row.trials = trials;
    int V_theory = (int)((double)cp.p / 10.0 + 0.5); row.V = V_theory;
    row.gttd_S = (int)(2.0 * sqrt((double)V_theory) + 0.5); if (row.gttd_S < 32) row.gttd_S = 32;
    row.gttd_S_v23 = (int)(pow((double)V_theory, 2.0 / 3.0) + 0.5);
    if (row.gttd_S_v23 <= row.gttd_S) row.gttd_S_v23 = row.gttd_S + 16;

    for (int tr = 0; tr < trials; tr++) {
        char tag[128];
        snprintf(tag, sizeof(tag), "ref3_3way_b%d_p%u_tr%d", cp.target_bits, cp.p, tr);
        uint64_t k_secret = sha256_scalar(tag, cp.r);
        Div D2 = div_mul(k_secret, G, &cp);

        uint64_t seed_g = 100000ULL + (uint64_t)cp.target_bits * 1000ULL + (uint64_t)tr * 19ULL;
        uint64_t seed_b = 200000ULL + (uint64_t)cp.target_bits * 1000ULL + (uint64_t)tr * 29ULL;
        uint64_t seed_r = 300000ULL + (uint64_t)cp.target_bits * 1000ULL + (uint64_t)tr * 37ULL;

        int full_rels = 0, full_rels23 = 0, V_tmp = 0;
        double rel_ms = 0, wied_ms = 0, rel23_ms = 0, wied23_ms = 0;

        SolveResult r_gttd   = solve_gttd_2007(&cp, G, D2, seed_g, row.gttd_S, &full_rels, &rel_ms, &wied_ms);
        SolveResult r_gttd23 = solve_gttd_2007(&cp, G, D2, seed_g + 777, row.gttd_S_v23, &full_rels23, &rel23_ms, &wied23_ms);
        SolveResult r_bic    = solve_bicyclic_ic_fast(&cp, G, D2, seed_b, 1, &V_tmp);
        SolveResult r_rho    = solve_pollard_rho_batch(&cp, G, D2, seed_r, 1);

        int ok = (r_gttd.k_found == k_secret) && (r_gttd23.k_found == k_secret)
              && (r_bic.k_found == k_secret) && (r_rho.k_found == k_secret)
              && div_eq(div_mul(k_secret, G, &cp), D2);
        if (!ok) { fprintf(stderr, "3-YONLU DOGRULAMA HATASI!\n"); exit(1); }
        if (tr == 0) {
            snprintf(row.sample_tag, sizeof(row.sample_tag), "%s", tag);
            row.sample_k_gttd = r_gttd.k_found; row.sample_k_bic = r_bic.k_found;
            row.sample_k_rho = r_rho.k_found; row.sample_D2 = D2;
        }
        row.verified++;
        row.gttd_avg_steps += (double)r_gttd.steps; row.gttd_avg_edges += (double)r_gttd.edges;
        row.gttd_avg_full_rels += (double)full_rels;
        row.gttd_avg_rel_ms += rel_ms; row.gttd_avg_wied_ms += wied_ms; row.gttd_avg_total_ms += r_gttd.elapsed_ms;
        row.gttd23_avg_steps += (double)r_gttd23.steps;
        row.gttd23_avg_rel_ms += rel23_ms; row.gttd23_avg_wied_ms += wied23_ms; row.gttd23_avg_total_ms += r_gttd23.elapsed_ms;
        row.bic_avg_steps += (double)r_bic.steps; row.bic_avg_edges += (double)r_bic.edges;
        row.bic_avg_init_ms += r_bic.extra_ms; row.bic_avg_total_ms += r_bic.elapsed_ms;
        row.rho_avg_steps += (double)r_rho.steps; row.rho_avg_ms += r_rho.elapsed_ms;
    }

    double inv_t = 1.0 / (double)trials;
    row.gttd_avg_steps *= inv_t; row.gttd_avg_edges *= inv_t; row.gttd_avg_full_rels *= inv_t;
    row.gttd_avg_rel_ms *= inv_t; row.gttd_avg_wied_ms *= inv_t; row.gttd_avg_total_ms *= inv_t;
    row.gttd_edges_over_V = row.gttd_avg_edges / (double)V_theory;
    row.gttd23_avg_steps *= inv_t; row.gttd23_avg_rel_ms *= inv_t;
    row.gttd23_avg_wied_ms *= inv_t; row.gttd23_avg_total_ms *= inv_t;
    row.bic_avg_steps *= inv_t; row.bic_avg_edges *= inv_t;
    row.bic_avg_init_ms *= inv_t; row.bic_avg_total_ms *= inv_t;
    row.bic_edges_over_V = row.bic_avg_edges / (double)V_theory;
    row.rho_avg_steps *= inv_t; row.rho_avg_ms *= inv_t;
    row.rho_theo_steps = sqrt(M_PI * (double)cp.r / 20.0);

    row.speedup_bic_vs_gttd_steps = row.gttd_avg_steps / row.bic_avg_steps;
    row.speedup_bic_vs_gttd_ms    = row.gttd_avg_total_ms / row.bic_avg_total_ms;
    row.speedup_bic_vs_gttd23_ms  = row.gttd23_avg_total_ms / row.bic_avg_total_ms;
    row.speedup_bic_vs_rho_steps  = row.rho_avg_steps / row.bic_avg_steps;
    row.speedup_bic_vs_rho_ms     = row.rho_avg_ms / row.bic_avg_total_ms;

    printf("[3-YONLU | %2db | T=1] p=%7u r=%13" PRIu64 " V=%6d | %d/%d (k_GTTD==k_Bic==k_Rho)\n",
           cp.target_bits, cp.p, cp.r, V_theory, row.verified, trials);
    printf("   1A. GTTD (2007) S=2*V^(1/2)=%4d : %9.1f steps (E/V=%.3f) | rel=%7.3fms + Wied=%7.3fms = %8.3fms\n",
           row.gttd_S, row.gttd_avg_steps, row.gttd_edges_over_V,
           row.gttd_avg_rel_ms, row.gttd_avg_wied_ms, row.gttd_avg_total_ms);
    printf("   1B. GTTD (2007) S=V^(2/3)  =%4d : %9.1f steps            | rel=%7.3fms + Wied=%7.3fms = %8.3fms\n",
           row.gttd_S_v23, row.gttd23_avg_steps,
           row.gttd23_avg_rel_ms, row.gttd23_avg_wied_ms, row.gttd23_avg_total_ms);
    printf("   2.  Bicyclic IC (|F_small|=0)    : %9.1f steps (E/V=%.3f) | linalg= 0.000ms             = %8.3fms\n",
           row.bic_avg_steps, row.bic_edges_over_V, row.bic_avg_total_ms);
    printf("   3.  Batch mu_10-Rho (B=%d)       : %9.1f steps (theo %.0f) |                             = %8.3fms\n",
           BATCH_B, row.rho_avg_steps, row.rho_theo_steps, row.rho_avg_ms);
    printf("   KAZANC: vs GTTD(V^1/2): %.2fx adim, %.2fx duvar | vs GTTD(V^2/3): %.2fx duvar | vs Rho: %.2fx adim, %.2fx duvar\n\n",
           row.speedup_bic_vs_gttd_steps, row.speedup_bic_vs_gttd_ms,
           row.speedup_bic_vs_gttd23_ms,
           row.speedup_bic_vs_rho_steps, row.speedup_bic_vs_rho_ms);
    return row;
}

static TwoWayRow run_two_way_benchmark(CurveParams cp, int trials, int threads, const char *run_tag) {
    Div G = find_generator_and_init_mu(&cp);
    TwoWayRow row; memset(&row, 0, sizeof(row));
    row.cp = cp; row.G = G; row.threads = threads; row.trials = trials;
    int V_theory = (int)((double)cp.p / 10.0 + 0.5); row.V = V_theory;

    for (int tr = 0; tr < trials; tr++) {
        char tag[128];
        snprintf(tag, sizeof(tag), "ref3_%s_b%d_p%u_T%d_tr%d", run_tag, cp.target_bits, cp.p, threads, tr);
        uint64_t k_secret = sha256_scalar(tag, cp.r);
        Div D2 = div_mul(k_secret, G, &cp);

        uint64_t seed_b = 400000ULL + (uint64_t)cp.target_bits * 1000ULL + (uint64_t)tr * 41ULL + (uint64_t)threads;
        uint64_t seed_r = 500000ULL + (uint64_t)cp.target_bits * 1000ULL + (uint64_t)tr * 53ULL + (uint64_t)threads;

        int V_tmp = 0;
        SolveResult r_bic = solve_bicyclic_ic_fast(&cp, G, D2, seed_b, threads, &V_tmp);
        SolveResult r_rho = solve_pollard_rho_batch(&cp, G, D2, seed_r, threads);

        int ok = (r_bic.k_found == k_secret) && (r_rho.k_found == k_secret)
              && div_eq(div_mul(k_secret, G, &cp), D2);
        if (!ok) { fprintf(stderr, "2-YONLU DOGRULAMA HATASI! bits=%d T=%d tr=%d\n", cp.target_bits, threads, tr); exit(1); }
        if (tr == 0) {
            snprintf(row.sample_tag, sizeof(row.sample_tag), "%s", tag);
            row.sample_k_bic = r_bic.k_found; row.sample_k_rho = r_rho.k_found; row.sample_D2 = D2;
        }
        row.verified++;
        row.bic_avg_steps += (double)r_bic.steps; row.bic_avg_edges += (double)r_bic.edges;
        row.bic_avg_init_ms += r_bic.extra_ms; row.bic_avg_total_ms += r_bic.elapsed_ms;
        row.rho_avg_steps += (double)r_rho.steps; row.rho_avg_ms += r_rho.elapsed_ms;
        if (r_bic.collapse_type >= 1 && r_bic.collapse_type <= 3) row.collapse_counts[r_bic.collapse_type]++;
    }

    double inv_t = 1.0 / (double)trials;
    row.bic_avg_steps *= inv_t; row.bic_avg_edges *= inv_t;
    row.bic_avg_init_ms *= inv_t; row.bic_avg_total_ms *= inv_t;
    row.bic_avg_solve_ms = row.bic_avg_total_ms - row.bic_avg_init_ms;
    if (row.bic_avg_solve_ms < 0.001) row.bic_avg_solve_ms = row.bic_avg_total_ms;
    row.bic_edges_over_V = row.bic_avg_edges / (double)V_theory;
    row.rho_avg_steps *= inv_t; row.rho_avg_ms *= inv_t;
    row.rho_theo_steps = sqrt(M_PI * (double)cp.r / 20.0);
    row.step_ratio = row.rho_avg_steps / row.bic_avg_steps;
    row.wallclock_speedup_solve = row.rho_avg_ms / row.bic_avg_solve_ms;
    row.wallclock_speedup_total = row.rho_avg_ms / row.bic_avg_total_ms;

    printf("[%s | %2db | T=%d] p=%7u r=%14" PRIu64 " V=%6d (init=%.2fms) | %d/%d OK\n",
           run_tag, cp.target_bits, threads, cp.p, cp.r, V_theory, row.bic_avg_init_ms, row.verified, trials);
    printf("   Bicyclic IC (ParDSU+Batch%d) : %10.1f steps, %9.1f edges (E/V=%.3f, c=[%d,%d,%d]) | solve=%7.2fms tot=%7.2fms\n",
           BATCH_B, row.bic_avg_steps, row.bic_avg_edges, row.bic_edges_over_V,
           row.collapse_counts[1], row.collapse_counts[2], row.collapse_counts[3],
           row.bic_avg_solve_ms, row.bic_avg_total_ms);
    printf("   mu_10-Rho   (Sharded+Batch%d): %10.1f steps (theo %10.1f)                          | tot  =%7.2fms\n",
           BATCH_B, row.rho_avg_steps, row.rho_theo_steps, row.rho_avg_ms);
    printf("   MARJ: Adim=%.3fx (teorik sqrt(5pi)=3.963x) | Duvar(toplam)=%.2fx | Duvar(cozum)=%.2fx %s\n\n",
           row.step_ratio, row.wallclock_speedup_total, row.wallclock_speedup_solve,
           row.wallclock_speedup_total >= 2.0 ? ">>> >=2x REKOR GALIBIYET! <<<" : "(IC onde)");
    return row;
}

static void write_three_way_json(FILE *jf, const ThreeWayRow *r, int comma) {
    fprintf(jf, "    {\n");
    fprintf(jf, "      \"bits\": %d, \"p\": %u, \"b\": %u, \"r\": %" PRIu64 ", \"orbits_V\": %d,\n",
            r->cp.target_bits, r->cp.p, r->cp.b, r->cp.r, r->V);
    fprintf(jf, "      \"generator_u\": [%u, %u, 1], \"generator_v\": [%u, %u],\n",
            r->G.u0, r->G.u1, r->G.v0, r->G.v1);
    fprintf(jf, "      \"trials\": %d, \"verified\": \"%d/%d\",\n", r->trials, r->verified, r->trials);
    fprintf(jf, "      \"gttd_small_base_S\": %d, \"gttd_avg_steps\": %.2f, \"gttd_avg_edges\": %.2f,\n",
            r->gttd_S, r->gttd_avg_steps, r->gttd_avg_edges);
    fprintf(jf, "      \"gttd_edges_over_V\": %.4f, \"gttd_avg_full_rels\": %.2f,\n",
            r->gttd_edges_over_V, r->gttd_avg_full_rels);
    fprintf(jf, "      \"gttd_avg_rel_ms\": %.4f, \"gttd_avg_wiedemann_ms\": %.4f, \"gttd_avg_total_ms\": %.4f,\n",
            r->gttd_avg_rel_ms, r->gttd_avg_wied_ms, r->gttd_avg_total_ms);
    fprintf(jf, "      \"gttd_v23_small_base_S\": %d, \"gttd_v23_avg_steps\": %.2f,\n",
            r->gttd_S_v23, r->gttd23_avg_steps);
    fprintf(jf, "      \"gttd_v23_avg_rel_ms\": %.4f, \"gttd_v23_avg_wiedemann_ms\": %.4f, \"gttd_v23_avg_total_ms\": %.4f,\n",
            r->gttd23_avg_rel_ms, r->gttd23_avg_wied_ms, r->gttd23_avg_total_ms);
    fprintf(jf, "      \"bicyclic_avg_steps\": %.2f, \"bicyclic_avg_edges\": %.2f, \"bicyclic_edges_over_V\": %.4f,\n",
            r->bic_avg_steps, r->bic_avg_edges, r->bic_edges_over_V);
    fprintf(jf, "      \"bicyclic_avg_init_ms\": %.4f, \"bicyclic_avg_linalg_ms\": 0.0, \"bicyclic_avg_total_ms\": %.4f,\n",
            r->bic_avg_init_ms, r->bic_avg_total_ms);
    fprintf(jf, "      \"rho_avg_steps\": %.2f, \"rho_theoretical_steps\": %.2f, \"rho_avg_ms\": %.4f,\n",
            r->rho_avg_steps, r->rho_theo_steps, r->rho_avg_ms);
    fprintf(jf, "      \"bicyclic_vs_gttd_step_speedup\": %.3f, \"bicyclic_vs_gttd_wallclock_speedup\": %.3f,\n",
            r->speedup_bic_vs_gttd_steps, r->speedup_bic_vs_gttd_ms);
    fprintf(jf, "      \"bicyclic_vs_gttd_v23_wallclock_speedup\": %.3f,\n", r->speedup_bic_vs_gttd23_ms);
    fprintf(jf, "      \"bicyclic_vs_rho_step_speedup\": %.3f, \"bicyclic_vs_rho_wallclock_speedup\": %.3f,\n",
            r->speedup_bic_vs_rho_steps, r->speedup_bic_vs_rho_ms);
    fprintf(jf, "      \"sample_verification\": {\"tag\": \"%s\", \"k_gttd\": %" PRIu64 ", \"k_bicyclic\": %" PRIu64 ", \"k_rho\": %" PRIu64 ", \"D2_u1\": %u, \"D2_u0\": %u, \"D2_v1\": %u, \"D2_v0\": %u}\n",
            r->sample_tag, r->sample_k_gttd, r->sample_k_bic, r->sample_k_rho,
            r->sample_D2.u1, r->sample_D2.u0, r->sample_D2.v1, r->sample_D2.v0);
    fprintf(jf, "    }%s\n", comma ? "," : "");
}

static void write_two_way_json(FILE *jf, const TwoWayRow *r, int comma) {
    fprintf(jf, "    {\n");
    fprintf(jf, "      \"bits\": %d, \"threads\": %d, \"p\": %u, \"b\": %u, \"r\": %" PRIu64 ", \"orbits_V\": %d,\n",
            r->cp.target_bits, r->threads, r->cp.p, r->cp.b, r->cp.r, r->V);
    fprintf(jf, "      \"generator_u\": [%u, %u, 1], \"generator_v\": [%u, %u],\n",
            r->G.u0, r->G.u1, r->G.v0, r->G.v1);
    fprintf(jf, "      \"trials\": %d, \"verified\": \"%d/%d\",\n", r->trials, r->verified, r->trials);
    fprintf(jf, "      \"bicyclic_avg_steps\": %.2f, \"bicyclic_avg_edges\": %.2f, \"bicyclic_edges_over_V\": %.4f,\n",
            r->bic_avg_steps, r->bic_avg_edges, r->bic_edges_over_V);
    fprintf(jf, "      \"bicyclic_avg_init_ms\": %.4f, \"bicyclic_avg_solve_ms\": %.4f, \"bicyclic_avg_total_ms\": %.4f,\n",
            r->bic_avg_init_ms, r->bic_avg_solve_ms, r->bic_avg_total_ms);
    fprintf(jf, "      \"bicyclic_collapse_counts\": {\"unicyclic_zero\": %d, \"bicyclic\": %d, \"two_pinned_merge\": %d},\n",
            r->collapse_counts[1], r->collapse_counts[2], r->collapse_counts[3]);
    fprintf(jf, "      \"rho_avg_steps\": %.2f, \"rho_theoretical_steps\": %.2f, \"rho_avg_ms\": %.4f,\n",
            r->rho_avg_steps, r->rho_theo_steps, r->rho_avg_ms);
    fprintf(jf, "      \"measured_step_ratio_rho_over_bicyclic\": %.4f,\n", r->step_ratio);
    fprintf(jf, "      \"wallclock_speedup_solve_only\": %.3f, \"wallclock_speedup_total\": %.3f,\n",
            r->wallclock_speedup_solve, r->wallclock_speedup_total);
    fprintf(jf, "      \"sample_verification\": {\"tag\": \"%s\", \"k_bicyclic\": %" PRIu64 ", \"k_rho\": %" PRIu64 ", \"D2_u1\": %u, \"D2_u0\": %u, \"D2_v1\": %u, \"D2_v0\": %u}\n",
            r->sample_tag, r->sample_k_bic, r->sample_k_rho,
            r->sample_D2.u1, r->sample_D2.u0, r->sample_D2.v1, r->sample_D2.v0);
    fprintf(jf, "    }%s\n", comma ? "," : "");
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif

    printf("====================================================================================================\n");
    printf("HAKEM-ZIRHLI CEPHE 3: GTTD (2007) 3-YONLU CANLI KIYAS + PARALEL IMMUTABLE-EDGE DSU 44b & 46b REKOR\n");
    printf("====================================================================================================\n\n");

    CurveParams c26 = init_mu10_curve(26,    5851,  8,        35297641ULL);
    CurveParams c30 = init_mu10_curve(30,   23291,  6,       555379771ULL);
    CurveParams c34 = init_mu10_curve(34,   92791, 53,      8690243411ULL);
    CurveParams c38 = init_mu10_curve(38,  371191, 24,    137790553501ULL);
    CurveParams c42 = init_mu10_curve(42, 1483151, 39,   2200092259361ULL);
    CurveParams c44 = init_mu10_curve(44, 3500771,  8,  12264922680011ULL);
    CurveParams c46 = init_mu10_curve(46, 6200071, 11,  38499313390141ULL);

    Div G34 = find_generator_and_init_mu(&c34);
    self_test_batch_engines(&c34, G34);
    printf("\n");

    printf("----------------------------------------------------------------------------------------------------\n");
    printf("BOLUM 1: 3-YONLU CANLI C11 YARISI — GTTD (2007) vs BICYCLIC COLLAPSE (|F|=0) vs BATCH mu_10-RHO\n");
    printf("----------------------------------------------------------------------------------------------------\n");
    CurveParams c3way[4] = {c26, c30, c34, c38};
    const int tr3way[4] = {10, 10, 8, 6};
    ThreeWayRow res3[4];
    for (int i = 0; i < 4; i++) res3[i] = run_three_way_benchmark(c3way[i], tr3way[i]);

    /* BOLUM 2: 8-Cekirdek Rekor Yarisi (34b, 38b, 42b, 44b, 46b) */
    printf("----------------------------------------------------------------------------------------------------\n");
    printf("BOLUM 2: 8-CEKIRDEK (T=8) IMMUTABLE-EDGE PARALEL BUFFERED DSU + BATCH-INV (B=%d) REKOR (34b..46b)\n", BATCH_B);
    printf("----------------------------------------------------------------------------------------------------\n");
    CurveParams c8c[5] = {c34, c38, c42, c44, c46};
    const int tr8c[5] = {10, 10, 10, 12, 5};
    TwoWayRow res8[5];
    for (int i = 0; i < 5; i++) res8[i] = run_two_way_benchmark(c8c[i], tr8c[i], 8, "8core");

    /* BOLUM 3: Ayni Termal/Frekans Pencerede Interleaved T=1 vs T=8 Olceklenme Kaniti (42b & 44b) */
    printf("----------------------------------------------------------------------------------------------------\n");
    printf("BOLUM 3: INTERLEAVED 1-CEKIRDEK (T=1) vs 8-CEKIRDEK (T=8) OLCEKLENME KANITI (42-BIT & 44-BIT)\n");
    printf("----------------------------------------------------------------------------------------------------\n");
    CurveParams sc_curves[2] = {c42, c44};
    TwoWayRow scale1t[2], scale8t[2];
    for (int si = 0; si < 2; si++) {
        CurveParams cp = sc_curves[si];
        Div G = find_generator_and_init_mu(&cp);
        int N = 5;
        int V_theory = (int)((double)cp.p / 10.0 + 0.5);
        memset(&scale1t[si], 0, sizeof(TwoWayRow));
        memset(&scale8t[si], 0, sizeof(TwoWayRow));
        scale1t[si].cp = cp; scale1t[si].G = G; scale1t[si].threads = 1; scale1t[si].trials = N; scale1t[si].V = V_theory;
        scale8t[si].cp = cp; scale8t[si].G = G; scale8t[si].threads = 8; scale8t[si].trials = N; scale8t[si].V = V_theory;
        for (int tr = 0; tr < N; tr++) {
            char tag[128];
            snprintf(tag, sizeof(tag), "ref3_scale_b%d_p%u_tr%d", cp.target_bits, cp.p, tr);
            uint64_t k_secret = sha256_scalar(tag, cp.r);
            Div D2 = div_mul(k_secret, G, &cp);
            uint64_t sb = 700000ULL + (uint64_t)cp.target_bits * 1000ULL + (uint64_t)tr * 61ULL;
            uint64_t sr = 800000ULL + (uint64_t)cp.target_bits * 1000ULL + (uint64_t)tr * 71ULL;
            int Vt = 0;
            SolveResult b1 = solve_bicyclic_ic_fast(&cp, G, D2, sb, 1, &Vt);
            SolveResult b8 = solve_bicyclic_ic_fast(&cp, G, D2, sb, 8, &Vt);
            SolveResult r1 = solve_pollard_rho_batch(&cp, G, D2, sr, 1);
            SolveResult r8 = solve_pollard_rho_batch(&cp, G, D2, sr, 8);
            if (b1.k_found != k_secret || b8.k_found != k_secret || r1.k_found != k_secret || r8.k_found != k_secret) {
                fprintf(stderr, "OLCEKLENME DOGRULAMA HATASI!\n"); exit(1);
            }
            if (tr == 0) {
                snprintf(scale1t[si].sample_tag, sizeof(scale1t[si].sample_tag), "%s", tag); scale1t[si].sample_k_bic = b1.k_found; scale1t[si].sample_k_rho = r1.k_found; scale1t[si].sample_D2 = D2;
                snprintf(scale8t[si].sample_tag, sizeof(scale8t[si].sample_tag), "%s", tag); scale8t[si].sample_k_bic = b8.k_found; scale8t[si].sample_k_rho = r8.k_found; scale8t[si].sample_D2 = D2;
            }
            scale1t[si].verified++; scale8t[si].verified++;
            scale1t[si].bic_avg_steps += (double)b1.steps; scale1t[si].bic_avg_edges += (double)b1.edges;
            scale1t[si].bic_avg_init_ms += b1.extra_ms; scale1t[si].bic_avg_total_ms += b1.elapsed_ms;
            scale1t[si].rho_avg_steps += (double)r1.steps; scale1t[si].rho_avg_ms += r1.elapsed_ms;
            scale8t[si].bic_avg_steps += (double)b8.steps; scale8t[si].bic_avg_edges += (double)b8.edges;
            scale8t[si].bic_avg_init_ms += b8.extra_ms; scale8t[si].bic_avg_total_ms += b8.elapsed_ms;
            scale8t[si].rho_avg_steps += (double)r8.steps; scale8t[si].rho_avg_ms += r8.elapsed_ms;
            if (b1.collapse_type >= 1 && b1.collapse_type <= 3) scale1t[si].collapse_counts[b1.collapse_type]++;
            if (b8.collapse_type >= 1 && b8.collapse_type <= 3) scale8t[si].collapse_counts[b8.collapse_type]++;
        }
        TwoWayRow *pair[2] = {&scale1t[si], &scale8t[si]};
        for (int pi = 0; pi < 2; pi++) {
            TwoWayRow *rw = pair[pi];
            double inv_n = 1.0 / (double)N;
            rw->bic_avg_steps *= inv_n; rw->bic_avg_edges *= inv_n;
            rw->bic_avg_init_ms *= inv_n; rw->bic_avg_total_ms *= inv_n;
            rw->bic_avg_solve_ms = rw->bic_avg_total_ms - rw->bic_avg_init_ms;
            rw->bic_edges_over_V = rw->bic_avg_edges / (double)V_theory;
            rw->rho_avg_steps *= inv_n; rw->rho_avg_ms *= inv_n;
            rw->rho_theo_steps = sqrt(M_PI * (double)cp.r / 20.0);
            rw->step_ratio = rw->rho_avg_steps / rw->bic_avg_steps;
            rw->wallclock_speedup_solve = rw->rho_avg_ms / rw->bic_avg_solve_ms;
            rw->wallclock_speedup_total = rw->rho_avg_ms / rw->bic_avg_total_ms;
        }
        printf("[Interleaved %db | %d/%d OK] IC: T=1 %.2fms (solve %.2fms) -> T=8 %.2fms (solve %.2fms) | Olceklenme=%.2fx (solve %.2fx)\n",
               cp.target_bits, N, N,
               scale1t[si].bic_avg_total_ms, scale1t[si].bic_avg_solve_ms,
               scale8t[si].bic_avg_total_ms, scale8t[si].bic_avg_solve_ms,
               scale1t[si].bic_avg_total_ms / scale8t[si].bic_avg_total_ms,
               scale1t[si].bic_avg_solve_ms / scale8t[si].bic_avg_solve_ms);
        printf("                         Rho: T=1 %.2fms -> T=8 %.2fms | Olceklenme=%.2fx | T=8 Duvar Marji=%.2fx\n\n",
               scale1t[si].rho_avg_ms, scale8t[si].rho_avg_ms,
               scale1t[si].rho_avg_ms / scale8t[si].rho_avg_ms,
               scale8t[si].wallclock_speedup_total);
    }

    double sc42_bic_solve = scale1t[0].bic_avg_solve_ms / scale8t[0].bic_avg_solve_ms;
    double sc42_bic_tot   = scale1t[0].bic_avg_total_ms / scale8t[0].bic_avg_total_ms;
    double sc42_rho       = scale1t[0].rho_avg_ms       / scale8t[0].rho_avg_ms;
    double sc44_bic_solve = scale1t[1].bic_avg_solve_ms / scale8t[1].bic_avg_solve_ms;
    double sc44_bic_tot   = scale1t[1].bic_avg_total_ms / scale8t[1].bic_avg_total_ms;
    double sc44_rho       = scale1t[1].rho_avg_ms       / scale8t[1].rho_avg_ms;

    printf("====================================================================================================\n");
    printf("OZET:\n");
    printf("  38-Bit 3-Yonlu (T=1): GTTD(V^1/2)=%.2fms (Wied=%.2fms) | GTTD(V^2/3)=%.2fms | Bicyclic=%.2fms | Rho=%.2fms\n",
           res3[3].gttd_avg_total_ms, res3[3].gttd_avg_wied_ms,
           res3[3].gttd23_avg_total_ms, res3[3].bic_avg_total_ms, res3[3].rho_avg_ms);
    printf("  42-Bit 8-Cekirdek   : Bicyclic tot=%.2fms (solve=%.2fms) vs Rho=%.2fms | Marj=%.2fx (solve %.2fx)\n",
           res8[2].bic_avg_total_ms, res8[2].bic_avg_solve_ms, res8[2].rho_avg_ms,
           res8[2].wallclock_speedup_total, res8[2].wallclock_speedup_solve);
    printf("  44-Bit 8-Cekirdek   : Bicyclic tot=%.2fms (solve=%.2fms) vs Rho=%.2fms | Marj=%.2fx (solve %.2fx)\n",
           res8[3].bic_avg_total_ms, res8[3].bic_avg_solve_ms, res8[3].rho_avg_ms,
           res8[3].wallclock_speedup_total, res8[3].wallclock_speedup_solve);
    printf("  46-Bit 8-Cekirdek   : Bicyclic tot=%.2fms (solve=%.2fms) vs Rho=%.2fms | Marj=%.2fx (solve %.2fx)\n",
           res8[4].bic_avg_total_ms, res8[4].bic_avg_solve_ms, res8[4].rho_avg_ms,
           res8[4].wallclock_speedup_total, res8[4].wallclock_speedup_solve);
    printf("  Olceklenme 1c->8c   : 42b IC solve=%.2fx (tot=%.2fx), Rho=%.2fx | 44b IC solve=%.2fx (tot=%.2fx), Rho=%.2fx\n",
           sc42_bic_solve, sc42_bic_tot, sc42_rho, sc44_bic_solve, sc44_bic_tot, sc44_rho);
    printf("====================================================================================================\n");

    FILE *jf = fopen("metrics.json", "w");
    if (!jf) { perror("metrics.json"); return 1; }
    fprintf(jf, "{\n");
    fprintf(jf, "  \"experiment\": \"Referee-Proof Apex Front 3: GTTD (2007) 3-Way Live Contrast + Montgomery Batch-Inversion Immutable-Edge Parallel Buffered DSU 44-Bit & 46-Bit 8-Core Record\",\n");
    fprintf(jf, "  \"architecture\": {\"batch_inversion_B\": %d, \"edge_buffer_cap\": %d, \"barrett_fp_mul\": true, \"mu10_inv_free_32B_aos_dsu\": true, \"immutable_edge_lockfree_find\": true, \"per_root_parallel_union\": true, \"sharded_rho_dp_stripes\": %d},\n",
            BATCH_B, EDGE_BATCH_CAP, DP_STRIPES);
    fprintf(jf, "  \"summary\": {\n");
    fprintf(jf, "    \"three_way_38bit_bicyclic_vs_gttd_v12_wallclock_speedup\": %.3f,\n", res3[3].speedup_bic_vs_gttd_ms);
    fprintf(jf, "    \"three_way_38bit_bicyclic_vs_gttd_v23_wallclock_speedup\": %.3f,\n", res3[3].speedup_bic_vs_gttd23_ms);
    fprintf(jf, "    \"three_way_38bit_bicyclic_vs_rho_wallclock_speedup\": %.3f,\n", res3[3].speedup_bic_vs_rho_ms);
    fprintf(jf, "    \"record_42bit_8core_bicyclic_solve_ms\": %.4f,\n", res8[2].bic_avg_solve_ms);
    fprintf(jf, "    \"record_42bit_8core_bicyclic_total_ms\": %.4f,\n", res8[2].bic_avg_total_ms);
    fprintf(jf, "    \"record_42bit_8core_rho_ms\": %.4f,\n", res8[2].rho_avg_ms);
    fprintf(jf, "    \"record_42bit_8core_wallclock_speedup_solve\": %.3f,\n", res8[2].wallclock_speedup_solve);
    fprintf(jf, "    \"record_42bit_8core_wallclock_speedup_total\": %.3f,\n", res8[2].wallclock_speedup_total);
    fprintf(jf, "    \"record_44bit_p\": %u, \"record_44bit_b\": %u, \"record_44bit_r\": %" PRIu64 ", \"record_44bit_V\": %d,\n",
            res8[3].cp.p, res8[3].cp.b, res8[3].cp.r, res8[3].V);
    fprintf(jf, "    \"record_44bit_8core_bicyclic_solve_ms\": %.4f,\n", res8[3].bic_avg_solve_ms);
    fprintf(jf, "    \"record_44bit_8core_bicyclic_total_ms\": %.4f,\n", res8[3].bic_avg_total_ms);
    fprintf(jf, "    \"record_44bit_8core_rho_ms\": %.4f,\n", res8[3].rho_avg_ms);
    fprintf(jf, "    \"record_44bit_8core_wallclock_speedup_solve\": %.3f,\n", res8[3].wallclock_speedup_solve);
    fprintf(jf, "    \"record_44bit_8core_wallclock_speedup_total\": %.3f,\n", res8[3].wallclock_speedup_total);
    fprintf(jf, "    \"record_46bit_p\": %u, \"record_46bit_b\": %u, \"record_46bit_r\": %" PRIu64 ", \"record_46bit_V\": %d,\n",
            res8[4].cp.p, res8[4].cp.b, res8[4].cp.r, res8[4].V);
    fprintf(jf, "    \"record_46bit_8core_bicyclic_solve_ms\": %.4f,\n", res8[4].bic_avg_solve_ms);
    fprintf(jf, "    \"record_46bit_8core_bicyclic_total_ms\": %.4f,\n", res8[4].bic_avg_total_ms);
    fprintf(jf, "    \"record_46bit_8core_rho_ms\": %.4f,\n", res8[4].rho_avg_ms);
    fprintf(jf, "    \"record_46bit_8core_wallclock_speedup_solve\": %.3f,\n", res8[4].wallclock_speedup_solve);
    fprintf(jf, "    \"record_46bit_8core_wallclock_speedup_total\": %.3f,\n", res8[4].wallclock_speedup_total);
    fprintf(jf, "    \"scaling_42bit_1c_to_8c_bicyclic_solve\": %.3f,\n", sc42_bic_solve);
    fprintf(jf, "    \"scaling_42bit_1c_to_8c_bicyclic_total\": %.3f,\n", sc42_bic_tot);
    fprintf(jf, "    \"scaling_42bit_1c_to_8c_rho\": %.3f,\n", sc42_rho);
    fprintf(jf, "    \"scaling_44bit_1c_to_8c_bicyclic_solve\": %.3f,\n", sc44_bic_solve);
    fprintf(jf, "    \"scaling_44bit_1c_to_8c_bicyclic_total\": %.3f,\n", sc44_bic_tot);
    fprintf(jf, "    \"scaling_44bit_1c_to_8c_rho\": %.3f\n", sc44_rho);
    fprintf(jf, "  },\n");

    fprintf(jf, "  \"three_way_gttd_vs_bicyclic_vs_rho\": [\n");
    for (int i = 0; i < 4; i++) write_three_way_json(jf, &res3[i], i < 3);
    fprintf(jf, "  ],\n");

    fprintf(jf, "  \"record_8core_bicyclic_vs_rho\": [\n");
    for (int i = 0; i < 5; i++) write_two_way_json(jf, &res8[i], i < 4);
    fprintf(jf, "  ],\n");

    fprintf(jf, "  \"scaling_1core_vs_8core\": [\n");
    write_two_way_json(jf, &scale1t[0], 1);
    write_two_way_json(jf, &scale8t[0], 1);
    write_two_way_json(jf, &scale1t[1], 1);
    write_two_way_json(jf, &scale8t[1], 0);
    fprintf(jf, "  ]\n");
    fprintf(jf, "}\n");
    fclose(jf);
    printf("Kaydedildi: metrics.json\n");

    free(g_arena.tbl); free(g_arena.pin_b); free(g_arena.pin_g);
    free(g_rho_tbl);
    return 0;
}
