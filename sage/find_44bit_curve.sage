#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
Hakem-Zirhli Zirve Laboratuvari — Cephe 3:
44-Bit & 46-Bit Asal Mertebeli Cins-2 mu_10 Egrileri (y^2 = x^5 + b, p = 11 mod 20)
Bagimsiz SageMath 10.9 Dogrulamasi + metrics.json 3-Yonlu (GTTD == Bicyclic == Rho) Teyidi
"""

import hashlib
import json
import os
import sys
import time
from sage.all import GF, PolynomialRing, is_prime, xgcd, floor, sqrt

CURVES_MU10 = [
    {"bits": 26, "p": 5851,    "b": 8,  "r": 35297641},
    {"bits": 30, "p": 23291,   "b": 6,  "r": 555379771},
    {"bits": 34, "p": 92791,   "b": 53, "r": 8690243411},
    {"bits": 38, "p": 371191,  "b": 24, "r": 137790553501},
    {"bits": 42, "p": 1483151, "b": 39, "r": 2200092259361},
    {"bits": 44, "p": 3500771, "b": 8,  "r": 12264922680011},
    {"bits": 46, "p": 6200071, "b": 11, "r": 38499313390141},
]


def sha256_scalar(tag: str, mod: int) -> int:
    dig = hashlib.sha256(tag.encode("utf-8")).digest()
    v = int.from_bytes(dig[:8], "big")
    return 2 + (v % (mod - 3))


def cantor_add(D1, D2, f):
    if D1 is None:
        return D2
    if D2 is None:
        return D1
    u1, v1 = D1
    u2, v2 = D2
    d1, e1, e2 = xgcd(u1, u2)
    d, c1, c2 = xgcd(d1, v1 + v2)
    s1, s2, s3 = c1 * e1, c1 * e2, c2
    u = (u1 * u2) // (d ** 2)
    v = ((s1 * u1 * v2 + s2 * u2 * v1 + s3 * (v1 * v2 + f)) // d) % u
    u = u.monic()
    while u.degree() > 2:
        u_new = ((f - v ** 2) // u).monic()
        v_new = (-v) % u_new
        u, v = u_new, v_new
    if u.degree() == 0:
        return None
    return (u, v % u)


def cantor_mul(k, D, f):
    acc = None
    cur = D
    k = int(k)
    while k > 0:
        if k & 1:
            acc = cantor_add(acc, cur, f)
        cur = cantor_add(cur, cur, f)
        k >>= 1
    return acc


def find_generator(p, b, r):
    F = GF(p)
    R = PolynomialRing(F, "x")
    x = R.gen()
    f = x**5 + F(b)
    pts = []
    for xv in range(1, p):
        yv2 = f(F(xv))
        if yv2 != 0 and yv2.is_square():
            pts.append((F(xv), yv2.sqrt()))
            if len(pts) == 2:
                break
    (x1, y1), (x2, y2) = pts
    u = (x - x1) * (x - x2)
    v = y1 * (x - x2) / (x1 - x2) + y2 * (x - x1) / (x2 - x1)
    G = (u, v)
    assert (f - v**2) % u == 0, "Mumford invarianti saglanmadi"
    assert cantor_mul(r, G, f) is None, "r * G != 0"
    return f, G


def verify_all_curves():
    t0 = time.time()
    print("=== SageMath 10.9 Bagimsiz Dogrulama: 26b..46b mu_10 (y^2 = x^5 + b) Egrileri ===")
    for entry in CURVES_MU10:
        bits = entry["bits"]
        p = entry["p"]
        b = entry["b"]
        r = entry["r"]
        assert is_prime(p), f"p asal degil: {p}"
        assert is_prime(r), f"r asal degil: {r}"
        assert p % 20 == 11, f"p != 11 mod 20: {p}"
        assert r.bit_length() == bits, f"bit uzunlugu hatali: {r.bit_length()} != {bits}"
        hw_lo = int(floor((sqrt(p) - 1) ** 4))
        hw_hi = int(floor((sqrt(p) + 1) ** 4)) + 1
        assert hw_lo <= r <= hw_hi, f"Hasse-Weil disi: r={r}, [{hw_lo}, {hw_hi}]"
        # p > 35 icin hw_hi < 2*hw_lo => asal r in [hw_lo, hw_hi] ve r*G=0, G!=0 => #Jac(C)(F_p) == r KESIN!
        assert hw_hi < 2 * hw_lo, "Hasse-Weil aralik tekilligi saglanmadi"

        f, G = find_generator(p, b, r)
        F = GF(p)
        R = f.parent()
        x = R.gen()
        g_prim = F.multiplicative_generator()
        zeta = g_prim ** ((p - 1) // 5)
        assert zeta**5 == 1 and zeta != 1
        # sigma*(D): u'(x) = x^2 + zeta*u1*x + zeta^2*u0, v'(x) = (v1/zeta)*x + v0
        sG = (x**2 + zeta * G[0][1] * x + (zeta**2) * G[0][0],
              (G[1][1] / zeta) * x + G[1][0])
        assert (f - sG[1]**2) % sG[0] == 0

        mu0 = 1
        base = 2
        while mu0 == 1:
            mu0 = pow(base, (r - 1) // 5, r)
            base += 1
        mu = None
        for e in range(1, 5):
            cand = pow(mu0, e, r)
            if cantor_mul(cand, G, f) == sG:
                mu = cand
                break
        assert mu is not None and pow(mu, 5, r) == 1 and mu != 1
        print(f"  [{bits:2d}b] p={p:7d} b={b:2d} r={r:14d} V={p//10:6d} zeta={int(zeta):7d} mu5={mu:14d} | Hasse-Weil + r*G=0 + sigma=mu*G OK!")

    print(f"Toplam 7/7 egri (44-bit ve 46-bit dahil) {time.time() - t0:.2f}s icinde %100 DOGRULANDI!")


def verify_metrics_json(metrics_path):
    with open(metrics_path, "r") as fh:
        data = json.load(fh)

    checked_3way = 0
    for entry in data.get("three_way_gttd_vs_bicyclic_vs_rho", []):
        p = int(entry["p"])
        b = int(entry["b"])
        r = int(entry["r"])
        assert is_prime(p) and is_prime(r)
        F = GF(p)
        R = PolynomialRing(F, "x")
        x = R.gen()
        f = x**5 + F(b)
        gu = entry["generator_u"]
        gv = entry["generator_v"]
        G = (x**2 + F(gu[1]) * x + F(gu[0]), F(gv[1]) * x + F(gv[0]))
        assert (f - G[1]**2) % G[0] == 0
        assert cantor_mul(r, G, f) is None

        sv = entry["sample_verification"]
        k_exp = sha256_scalar(sv["tag"], r)
        assert int(sv["k_gttd"]) == k_exp
        assert int(sv["k_bicyclic"]) == k_exp
        assert int(sv["k_rho"]) == k_exp
        D2 = cantor_mul(k_exp, G, f)
        assert int(D2[0][1]) == int(sv["D2_u1"]) and int(D2[0][0]) == int(sv["D2_u0"])
        assert int(D2[1][1]) == int(sv["D2_v1"]) and int(D2[1][0]) == int(sv["D2_v0"])
        checked_3way += 1

    checked_8c = 0
    for key in ("record_8core_bicyclic_vs_rho", "scaling_1core_vs_8core"):
        for entry in data.get(key, []):
            p = int(entry["p"])
            b = int(entry["b"])
            r = int(entry["r"])
            assert is_prime(p) and is_prime(r)
            F = GF(p)
            R = PolynomialRing(F, "x")
            x = R.gen()
            f = x**5 + F(b)
            gu = entry["generator_u"]
            gv = entry["generator_v"]
            G = (x**2 + F(gu[1]) * x + F(gu[0]), F(gv[1]) * x + F(gv[0]))
            assert (f - G[1]**2) % G[0] == 0
            assert cantor_mul(r, G, f) is None
            hw_lo = int(floor((sqrt(p) - 1) ** 4))
            hw_hi = int(floor((sqrt(p) + 1) ** 4)) + 1
            assert hw_lo <= r <= hw_hi and hw_hi < 2 * hw_lo

            sv = entry["sample_verification"]
            k_exp = sha256_scalar(sv["tag"], r)
            assert int(sv["k_bicyclic"]) == k_exp
            assert int(sv["k_rho"]) == k_exp
            D2 = cantor_mul(k_exp, G, f)
            assert int(D2[0][1]) == int(sv["D2_u1"]) and int(D2[0][0]) == int(sv["D2_u0"])
            assert int(D2[1][1]) == int(sv["D2_v1"]) and int(D2[1][0]) == int(sv["D2_v0"])
            checked_8c += 1

    print(f"[SageMath 10.9 Bagimsiz Teyit] 3-Yonlu ({checked_3way}/{checked_3way} k_GTTD==k_Bicyclic==k_Rho) + 8-Cekirdek Rekor ({checked_8c}/{checked_8c} 44b & 46b dahil) %100 DOGRULANDI!")


def main():
    if len(sys.argv) >= 3 and sys.argv[1] == "--verify":
        verify_metrics_json(sys.argv[2])
    else:
        verify_all_curves()


if __name__ == "__main__":
    main()
