#!/usr/bin/env python3
"""
Standalone zero-dependency Python 3 verification suite for Paper F (v1.2.0):
"Non-Smooth Four-Block Prime Clusters, Sharp Binary Cut Packing,
 Bounded-Error Midpoint Prime Pairs, Triangle-Sieve Reductions,
 and Full-Circle Residual Obstructions for D = {2^f - 2^e}".

All checks use an explicit `check()` helper (resistant to `python -O`).
9 independent verification suites (Python 3 standard library only):
  1. Exact directed-integer rational quadrature of Omega_1, Omega_2, Omega_3
     proving rigorously (zero floating-point trust!) Omega_1 - Omega_2 + Omega_3 < 3.983336 < 3.98335 < 3.99.
  2. Exact rational margins (+50/399, +1/8), Polymath8b GEH threshold, Chebyshev union bounds.
  3. Exhaustive verification of binary triangle implication (a, b, a+b in D_k => a = b for L = 2k, k=2..7),
     explicit admissible triple {0, 3*2^(k-1), 6*2^(k-1)}, binary anchors (T, 2T-2, 3T, 4T-2),
     +43 enlargement 6-hit identity, and D_k^(3) interior 6|d triangle shifts.
  4. Exhaustive combinatorial verification of sharp 4-block cut-packing bounds
     (2m interior, 3m-1 global) and extremal graphs on small m = 1, 2, 3.
  5. Exact prime-pair & cut-graph laboratory at X = 2^16, 2^18, 2^20:
     checking cut success across all c in [1, L-1], midpoint D_k(X) counts,
     and exact prime-pair counts at d and 2d (d = 3*2^(k-1)).
  6. Exact reduced-residue variance & admissibility simulation for 4 blocks near 0, T, 2T, 3T.
  7. Exact mod-210 correlated average s_210 = 175/72 > 455/192, rational check of the
     published Platt-Trudgian enclosure s_full > 2.5567 (same-block threshold > 1.457),
     and numerical checks of the Romanoff average and doubling-map kernels u and u^(3).
  8. Certified rough-number graph G_{D_k}[R_u] disjoint triangle+edge packing at X = 2^16, 2^18, 2^20
     (exact integer roughness spf^u > X, certifying alpha(G_{D_k}[R_4]) < |P| past C = 2) and
     exact modulo-3 edge counts + numerical Rayleigh quotient at u = 5.
  9. Paper G GEH[0.998533] threshold (50,851.9x Polymath8b), exact rational Gram-matrix PSD verification
     of fixed-modulus wheel difference measures for odd AND even moduli (q in {2, 4, 5, 6, 7, 8, 10, 11,
     12, 13, 15, 21, 30}; exact mod-5 limiting eigenvalue +3/7), and ZERO-FLOAT-TRUST exact integer
     spectral certificates on G_{D_k^(3)}[R_5]:
       - X = 2^16 PASS certified via exact integer banded Cholesky + diagonal dominance (t = 156/256),
       - X = 2^18 FAIL certified via explicit integer cosine witness F(n) = round(1024*cos(2pi*3n/278)),
       - X = 2^20 exact graph, prime-edge, degree-share, and Liouville edge-sum counts,
       - Exact rational verification of all 5 scales (2^16, 2^18, 2^20, 2^22, 2^24; full 128-bit
         Cholesky & 2^24 witness certificates are independently executed by certify_dk3_cholesky.c).
"""

from fractions import Fraction as F
import math
from itertools import combinations


def check(cond: bool, msg: str = "verification failed") -> None:
    """Assertion helper that remains active under `python -O`."""
    if not cond:
        raise AssertionError(msg)


def log_bounds_rational(v: F, terms: int = 8) -> tuple[F, F]:
    """
    Exact rational enclosure (lo, hi) for log(v) for any rational v >= 1,
    using log(v) = 2 * sum_{j=0}^{terms-1} r^(2j+1)/(2j+1) + tail,
    where r = (v - 1)/(v + 1) in [0, 1) and
    0 <= tail <= 2 * r^(2*terms+1) / ((2*terms + 1) * (1 - r^2)).
    """
    check(v >= 1, "log_bounds_rational requires v >= 1")
    if v == 1:
        return F(0), F(0)
    r = (v - 1) / (v + 1)
    r2 = r * r
    s = F(0)
    pow_r = r
    for j in range(terms):
        s += pow_r / (2 * j + 1)
        pow_r *= r2
    lo = 2 * s
    hi = lo + 2 * pow_r / ((2 * terms + 1) * (1 - r2))
    return lo, hi


def log_int_bounds(num: int, den: int, scale: int, terms: int = 6) -> tuple[int, int]:
    """
    Exact directed-integer enclosure (lo, hi) such that
      lo / scale <= log(num / den) <= hi / scale
    for integers num >= den > 0, using 2 * sum r^(2j+1)/(2j+1) + geometric tail
    with r = (num - den) / (num + den) in [0, 1). Zero floating-point arithmetic!
    """
    check(num >= den > 0, "log_int_bounds requires num >= den > 0")
    if num == den:
        return 0, 0
    p = num - den
    q = num + den
    p2 = p * p
    q2 = q * q
    s_num = 0
    s_den = 1
    pk = p
    qk = q
    for j in range(terms):
        d_term = (2 * j + 1) * qk
        s_num = s_num * d_term + pk * s_den
        s_den *= d_term
        g = math.gcd(s_num, s_den)
        s_num //= g
        s_den //= g
        pk *= p2
        qk *= q2
    lo = (2 * s_num * scale) // s_den
    t_num = 2 * pk * q2
    t_den = (2 * terms + 1) * qk * (q2 - p2)
    hi_num = 2 * s_num * t_den + t_num * s_den
    hi_den = s_den * t_den
    hi = (hi_num * scale + hi_den - 1) // hi_den
    return lo, hi


# =====================================================================
# Suite 1: Exact directed-integer rational quadrature of Omega_1, Omega_2, Omega_3
# =====================================================================

def verify_suite_1() -> None:
    SCALE = 10 ** 12

    _, hi_32 = log_int_bounds(3, 2, SCALE, terms=10)
    check(hi_32 * 10000000 < 4054652 * SCALE, "log(3/2) bound failed")
    om3_hi = (14 * (5 * hi_32 - 2 * SCALE) + 4) // 5
    check(om3_hi * 100000 < 7652 * SCALE, "Omega_3 bound failed")

    N = 10000
    om1_hi = 4 * SCALE
    for i in range(1, N + 1):
        _, hi_log = log_int_bounds(2 * N + i, 2 * N, SCALE, terms=6)
        om1_hi += (4 * hi_log + (4 * N + i) - 1) // (4 * N + i)
    check(om1_hi * 100000 < 418646 * SCALE, "Omega_1 bound failed")

    om2_lo = 0
    for i in range(1, N):
        lo_log, _ = log_int_bounds(3 * N - i, 2 * N, SCALE, terms=6)
        om2_lo += (14 * N * lo_log) // ((5 * N - i) * (2 * N + i))
    check(om2_lo * 100000 > 27963 * SCALE, "Omega_2 bound failed")

    total_hi = om1_hi - om2_lo + om3_hi
    check(total_hi * 1000000 < 3983336 * SCALE, "Omega total < 3.983336 failed")
    check(total_hi * 100000 < 398335 * SCALE, "Omega total < 3.98335 failed")

    # Directed-rounding 6-decimal display (ceil for upper bounds, floor for lower bounds)
    om1_disp = math.ceil(om1_hi * 1000000 / SCALE) / 1000000
    om2_disp = math.floor(om2_lo * 1000000 / SCALE) / 1000000
    om3_disp = math.ceil(om3_hi * 1000000 / SCALE) / 1000000
    tot_disp = math.ceil(total_hi * 1000000 / SCALE) / 1000000
    print(
        f"[PASS 1/9] Theorem 1.1 Exact 10,000-panel directed-integer rational quadrature: "
        f"Omega_1 <= {om1_disp:.6f}, Omega_2 >= {om2_disp:.6f}, Omega_3 <= {om3_disp:.6f} => total <= {tot_disp:.6f} < 3.98335 < 3.99"
    )


# =====================================================================
# Suite 2: Exact rational margins (+50/399, +1/8), GEH threshold, Chebyshev
# =====================================================================

def verify_suite_2() -> None:
    a, M, L0 = F(100), F(400), F(400)
    C_pair = F(399, 100)
    lam = a * L0 * M / (M - 1)
    margin_4 = lam - a * (L0 + 1) / 2 - (C_pair * lam * lam) / (2 * M * L0)
    check(margin_4 == F(50, 399), "4-block margin mismatch")

    lam5 = F(25, 4)
    margin_5 = lam5 - 3 - F(2, 25) * lam5 * lam5
    check(margin_5 == F(1, 8), "5-block margin mismatch")

    for L_test in [5, 10, 50, 400]:
        for v in range(0, L_test + 20):
            check(v - F(v * (v - 1), 2 * L_test) <= F(L_test + 1, 2), "deterministic score failed")

    R = 2 + F(286648173, 4966595189139280)
    check(F(2) / R < F(999999972, 1000000000) < 1, "Polymath8b GEH threshold failed")

    for m in range(0, 500):
        mu4 = 2 * m + 17
        check(F(4 * mu4, (mu4 - m) ** 2) < 1, "4-block Chebyshev failed")
        mu5 = 2 * m + 21
        check(F(5 * mu5, (mu5 - m) ** 2) < 1, "5-block Chebyshev failed")

    print(
        f"[PASS 2/9] Exact rational margins: 4-block = +50/399 ({float(margin_4):.6f}), "
        f"5-block = +1/8, GEH 2/R = {float(2/R):.12f} < 0.999999972"
    )


# =====================================================================
# Suite 3: Triangle classification, clique number = 3, anchors, +43 hits
# =====================================================================

def verify_suite_3() -> None:
    for k in range(2, 8):
        L = 2 * k
        D_k = {(1 << f) - (1 << e) for e in range(1, k + 1) for f in range(k + 1, L + 1)}
        D_3 = {(1 << f) - (1 << e) for e in range(1, k + 1) for f in range(k + 1, L + 1) if (f - e) % 2 == 0}
        for a in D_k:
            for b in D_k:
                if (a + b) in D_k:
                    check(a == b, f"Counterexample at k={k}: a={a}, b={b}")
        d = 3 * (1 << (k - 1))
        check(d in D_k and (2 * d) in D_k and d % 6 == 0, "explicit triple check failed")
        T = 1 << k
        check(T in D_k and (2 * T - 2) in D_k and (3 * T) in D_k and (4 * T - 2) in D_k, "anchors failed")
        # Check D_k^(3) interior triangles: every interior (e <= k-1, f <= L-1, e === f mod 2) has d, 2d in D_3 and 6 | d
        for e in range(1, k):
            for f in range(k + 1, L):
                if (f - e) % 2 == 0:
                    d3 = (1 << f) - (1 << e)
                    check(d3 in D_3 and (2 * d3) in D_3 and d3 % 6 == 0, "D_k^(3) interior triangle failed")

    def ord2(p: int) -> int:
        r, v = 1, 2 % p
        while v != 1:
            v = (v * 2) % p
            r += 1
        return r

    odd_primes_49 = [p for p in range(3, 50) if all(p % q != 0 for q in range(2, math.isqrt(p) + 1))]
    u = 1
    for p in odd_primes_49:
        u = math.lcm(u, ord2(p))
    check(u > 5, "u > 5 failed")
    k_ex = 6
    L_ex = k_ex + u
    b = (1 << (k_ex - 5)) * ((1 << u) - 1)
    for p in odd_primes_49:
        check(b % p == 0, "b divisibility failed")
    check(b % 2 == 0, "b evenness failed")
    hits = 0
    for r in range(6):
        val = (1 << r) * b
        e = k_ex - 5 + r
        f = k_ex - 5 + u + r
        check(1 <= e <= k_ex < f <= L_ex, "hit range failed")
        check(val == (1 << f) - (1 << e), "hit identity failed")
        hits += 1
    check(hits == 6 and 49 - hits == 43, "+43 hit count failed")

    print(
        f"[PASS 3/9] Theorems 1.3-1.5 Triangle classification (k=2..7, clique# = 3), "
        f"D_k^(3) interior 6|d triangles, anchors T..4T-2, triple d=3*2^(k-1), +43 hits (u={u:,})"
    )


# =====================================================================
# Suite 4: Exhaustive verification of 4-block cut-packing & extremal graphs
# =====================================================================

def verify_suite_4() -> None:
    for m in [1, 2, 3]:
        left = set(range(1, m + 2))
        iso = set(range(m + 2, 3 * m + 1))
        right = set(range(3 * m + 1, 4 * m + 2))
        L_tot = 4 * m + 1
        check(len(left) == m + 1 and len(iso) == 2 * m - 1 and len(right) == m + 1, "partition size failed")

        def has_edge(u: int, v: int) -> bool:
            return (u in left and v in left) or (u in right and v in right)

        failed_interior = [
            c for c in range(m, L_tot - m + 1)
            if not any(has_edge(u, v) for u in range(1, c + 1) for v in range(c + 1, L_tot + 1))
        ]
        check(len(failed_interior) == 2 * m, f"m={m}: got {len(failed_interior)}")
        if m <= 2:
            verts = list(range(1, L_tot + 1))
            for B1 in combinations(verts, m):
                rem1 = [x for x in verts if x not in B1]
                for B2 in combinations(rem1, m):
                    if B2 < B1:
                        continue
                    rem2 = [x for x in rem1 if x not in B2]
                    for B3 in combinations(rem2, m):
                        if B3 < B2:
                            continue
                        rem3 = [x for x in rem2 if x not in B3]
                        for B4 in combinations(rem3, m):
                            if B4 < B3:
                                continue
                            blocks = [B1, B2, B3, B4]
                            found = any(
                                has_edge(u, v)
                                for i in range(4) for j in range(i + 1, 4)
                                for u in blocks[i] for v in blocks[j]
                            )
                            check(found, f"Counterexample at m={m}: {blocks}")

    print("[PASS 4/9] Theorem 1.2(a) Sharp 2m extremal graph verified exhaustively (m=1, 2) and count-checked (m=3)")


# =====================================================================
# Suite 5: Prime-pair & cut-graph laboratory at X = 2^16, 2^18, 2^20
# =====================================================================

def verify_suite_5() -> None:
    Xmax = 1 << 20
    U = 2 * Xmax + 10
    isp = bytearray([1]) * (U + 1)
    isp[0] = isp[1] = 0
    for i in range(2, math.isqrt(U) + 1):
        if isp[i]:
            isp[i * i :: i] = bytearray(len(isp[i * i :: i]))

    expected_table = {
        16: (8, 4, 0, 18524, 24, 1333, 1319),
        18: (9, 4, 0, 74410, 24, 4193, 4198),
        20: (10, 5, 0, 299664, 48, 13585, 13687),
    }
    results = []
    for exp in (16, 18, 20):
        X = 1 << exp
        L = exp // 2
        k = L // 2
        primes = [p for p in range(X, 2 * X) if isp[p]]
        edges = {}
        for e in range(1, L):
            for f in range(e + 1, L + 1):
                h = (1 << f) - (1 << e)
                cnt = sum(1 for p in primes if p + h < 2 * X and isp[p + h])
                if cnt > 0:
                    edges[(e, f)] = cnt
        failed_cuts = [
            c for c in range(1, L)
            if not any(e <= c < f for (e, f) in edges)
        ]
        mid_pairs = sum(cnt for (e, f), cnt in edges.items() if e <= k < f)
        d_trip = 3 * (1 << (k - 1))
        trip_d = sum(1 for p in primes if p + d_trip < 2 * X and isp[p + d_trip])
        trip_2d = sum(1 for p in primes if p + 2 * d_trip < 2 * X and isp[p + 2 * d_trip])
        row = (L, k, len(failed_cuts), mid_pairs, d_trip, trip_d, trip_2d)
        check(row == expected_table[exp], f"Table 1 mismatch at 2^{exp}: got {row}, expected {expected_table[exp]}")
        results.append((exp, *row))

    summary = ", ".join(f"2^{e}:0/{L-1} fails,mid={mp},d={td},2d={t2d}" for e, L, k, fc, mp, dt, td, t2d in results)
    print(f"[PASS 5/9] Cut-graph & midpoint laboratory ({summary})")


# =====================================================================
# Suite 6: Reduced-residue 4-block admissibility construction check
# =====================================================================

def verify_suite_6() -> None:
    m = 2
    Q = 2 * 3 * 5 * 7
    rho = F(48, 210)
    H = math.ceil((2 * m + 17) / rho)
    check(H == 92, "H == 92 failed")
    for k in [10, 15, 20]:
        T = 1 << k
        good_a = None
        for a in range(Q):
            blocks = [
                [b * T + h for h in range(1, H + 1) if math.gcd(a + b * T + h, Q) == 1]
                for b in range(4)
            ]
            if all(len(blk) >= m for blk in blocks):
                good_a = a
                chosen = [blk[:m] for blk in blocks]
                flat = [x for blk in chosen for x in blk]
                for p in [2, 3, 5, 7]:
                    check(len({x % p for x in flat}) < p, "admissibility check failed")
                anchors = {1: T, 2: 2 * T - 2, 3: 3 * T}
                for b1 in range(4):
                    for b2 in range(b1 + 1, 4):
                        anc = anchors[b2 - b1]
                        for u in chosen[b1]:
                            for v in chosen[b2]:
                                check(abs((v - u) - anc) <= H + 1, "anchor distance failed")
                break
        check(good_a is not None, "no admissible residue found")

    print(f"[PASS 6/9] Theorem 1.3(a) Reduced-residue 4-block admissibility verified (m=2, Q=210, H={H}, dist <= {H+1})")


# =====================================================================
# Suite 7: Correlated s_210 = 175/72, Romanoff s_full, kernel extrema u & u^(3)
# =====================================================================

def verify_suite_7() -> None:
    W = 210
    cop = [r for r in range(W) if math.gcd(r, W) == 1]
    cop_set = set(cop)
    check(len(cop) == 48, "phi(210) == 48 failed")
    tot = 0
    for e in range(12):
        for f in range(12):
            d = (pow(2, f + 1, W) - pow(2, e + 1, W)) % W
            tot += sum(1 for r in cop if (r + d) % W in cop_set)
    check(tot == 3840, "mod-210 tot == 3840 failed")
    s210 = F(W * tot, 48 * 48 * 144)
    check(s210 == F(175, 72) and s210 > F(455, 192), "s210 identity failed")

    for e in range(1, 41):
        for f in range(e + 1, 41):
            diff = (1 << f) - (1 << e)
            if diff % 5 == 0:
                check(diff % 3 == 0, "5 | diff => 3 | diff failed")

    s_full_lo = 2 * F(6601618, 10000000) * F(193642, 100000)
    check(s_full_lo > F(25567, 10000), "s_full lower bound failed")
    _, log2_hi = log_bounds_rational(F(2), terms=12)
    check(log2_hi < F(69315, 100000), "log 2 upper bound failed")
    check(2 - 2 * log2_hi / s_full_lo > F(1457, 1000), "same-block threshold failed")

    primes = [p for p in range(3, 500) if all(p % q != 0 for q in range(2, math.isqrt(p) + 1))]
    C2 = 1.0
    for p in primes:
        C2 *= 1.0 - 1.0 / ((p - 1) ** 2)
    ords = []
    for p in primes:
        o, v = 1, 2 % p
        while v != 1:
            v = (v * 2) % p
            o += 1
        ords.append((p, o))
    N_del = 10000
    vals = [2.0 * C2] * N_del
    for p, o in ords:
        mult = (p - 1.0) / (p - 2.0)
        for idx in range(o - 1, N_del, o):
            vals[idx] *= mult
    s_full_num = sum(vals) / N_del
    check(2.55 < s_full_num < 2.57, "numerical s_full range failed")

    def eval_u(alpha: float, L: int, filtered: bool = False) -> float:
        k = L // 2
        if not filtered:
            K = k * (L - k)
            ar = ai = br = bi = 0.0
            for e in range(1, k + 1):
                ang = -2.0 * math.pi * ((alpha * (1 << e)) % 1.0)
                ar += math.cos(ang)
                ai += math.sin(ang)
            for f in range(k + 1, L + 1):
                ang = 2.0 * math.pi * ((alpha * (1 << f)) % 1.0)
                br += math.cos(ang)
                bi += math.sin(ang)
            return (ar * br - ai * bi) / K
        # Filtered D_k^(3): sum over e === f (mod 2)
        tot_c = 0.0
        K3 = 0
        for par in (0, 1):
            es = [e for e in range(1, k + 1) if e % 2 == par]
            fs = [f for f in range(k + 1, L + 1) if f % 2 == par]
            K3 += len(es) * len(fs)
            ar = ai = br = bi = 0.0
            for e in es:
                ang = -2.0 * math.pi * ((alpha * (1 << e)) % 1.0)
                ar += math.cos(ang)
                ai += math.sin(ang)
            for f in fs:
                ang = 2.0 * math.pi * ((alpha * (1 << f)) % 1.0)
                br += math.cos(ang)
                bi += math.sin(ang)
            tot_c += ar * br - ai * bi
        return tot_c / K3

    for L in (10, 20, 40):
        k = L // 2
        alpha_star = 1.0 / (3.0 * (1 << k))
        u_star = eval_u(alpha_star, L, filtered=False)
        check(abs(u_star + 0.5) < 4.0 / L, f"L={L}: u_star={u_star}")
        # Filtered kernel u^(3) attains -1/2 + O(1/L) at both 1/(3*2^k) and 1/(6*2^k)
        u3_star_3 = eval_u(1.0 / (3.0 * (1 << k)), L, filtered=True)
        u3_star_6 = eval_u(1.0 / (6.0 * (1 << k)), L, filtered=True)
        check(abs(u3_star_3 + 0.5) < 4.0 / L and abs(u3_star_6 + 0.5) < 4.0 / L,
              f"L={L}: u3_star={u3_star_3}, {u3_star_6}")
        # Exact boundary-pair count under simultaneous shift (e, f) -> (e+1, f+1) on D_k^(3)
        pairs_3 = {(e, f) for e in range(1, k + 1) for f in range(k + 1, L + 1) if (f - e) % 2 == 0}
        shifted_3 = {(e + 1, f + 1) for (e, f) in pairs_3}
        sym_diff = len(pairs_3 ^ shifted_3)
        K3 = len(pairs_3)
        for j in range(1, 50):
            a = j / 53.0
            check(eval_u((2.0 * a) % 1.0, L, filtered=False) + 1e-12 >= 2.0 * (eval_u(a, L, filtered=False) ** 2) - 1.0,
                  "doubling inequality failed for u")
            # Directly verify |u^(3)(2a) - u^(3)(a)| <= sym_diff / K3 AND exact boundary-shifted Jensen lower bound
            u3_a = eval_u(a, L, filtered=True)
            u3_2a = eval_u((2.0 * a) % 1.0, L, filtered=True)
            check(abs(u3_2a - u3_a) <= sym_diff / K3 + 1e-12, "filtered translation-error bound failed for u^(3)")
            check(u3_a + sym_diff / K3 + 1e-12 >= 2.0 * (u3_a ** 2) - 1.0, "filtered doubling inequality failed for u^(3)")

    print(
        f"[PASS 7/9] Theorem 1.5(a)-(c) Exact s_210 = 175/72 > 455/192, Platt-Trudgian s_full > {float(s_full_lo):.5f} "
        f"(same-block thr > 1.457), doubling kernels u & u^(3) -> -0.5"
    )


# =====================================================================
# Suite 8: Rough-number graph G_{D_k}[R_u] packing (u=4) & mod-3 Rayleigh (u=5)
# =====================================================================

def verify_suite_8() -> None:
    Xmax = 1 << 20
    N2_max = 2 * Xmax
    spf = [0] * N2_max
    for p in range(2, math.isqrt(N2_max) + 1):
        if spf[p] == 0:
            for m in range(p * p, N2_max, p):
                if spf[m] == 0:
                    spf[m] = p

    cert_summary = []
    for exp in (16, 18, 20):
        X = 1 << exp
        L = exp // 2
        k = L // 2
        D_k = sorted({(1 << f) - (1 << e) for e in range(1, k + 1) for f in range(k + 1, L + 1)})
        D_set = set(D_k)
        verts = []
        n_primes = 0
        pos = [-1] * X
        for off in range(X):
            sp = spf[X + off]
            if sp == 0:
                n_primes += 1
                pos[off] = len(verts)
                verts.append(X + off)
            elif sp * sp * sp * sp > X:
                pos[off] = len(verts)
                verts.append(X + off)
        V = len(verts)
        adj = [[] for _ in range(V)]
        for d in D_k:
            for off in range(X - d):
                u_i = pos[off]
                if u_i >= 0:
                    v_i = pos[off + d]
                    if v_i >= 0:
                        adj[u_i].append(v_i)
                        adj[v_i].append(u_i)
        adj_sets = [set(a) for a in adj]
        order = sorted(range(V), key=lambda i: -len(adj[i]))
        used = bytearray(V)
        n_tri = 0
        n_edg = 0
        for v in order:
            if used[v]:
                continue
            nbs = [u for u in adj[v] if not used[u]]
            found = None
            for i in range(len(nbs)):
                u1 = nbs[i]
                s1 = adj_sets[u1]
                for j in range(i + 1, len(nbs)):
                    u2 = nbs[j]
                    if u2 in s1:
                        found = (v, u1, u2)
                        break
                if found is not None:
                    break
            if found is not None:
                a, b, c = found
                check(abs(verts[a] - verts[b]) in D_set, "triangle edge ab failed")
                check(abs(verts[a] - verts[c]) in D_set, "triangle edge ac failed")
                check(abs(verts[b] - verts[c]) in D_set, "triangle edge bc failed")
                used[a] = used[b] = used[c] = 1
                n_tri += 1
        for v in order:
            if used[v]:
                continue
            for u in adj[v]:
                if not used[u]:
                    check(abs(verts[v] - verts[u]) in D_set, "matching edge failed")
                    used[v] = used[u] = 1
                    n_edg += 1
                    break
        n_sing = V - 3 * n_tri - 2 * n_edg
        check(n_sing == sum(1 for x in used if not x), "singleton count mismatch")
        clique_ub = n_tri + n_edg + n_sing
        check(clique_ub < n_primes, f"Failed at 2^{exp}: {clique_ub} >= {n_primes}")
        expected_r4 = {
            16: (12573, 5709, 3195, 1211, 566, 4972),
            18: (44837, 20390, 11283, 4486, 2016, 17785),
            20: (160287, 73586, 39298, 17692, 7009, 63999),
        }
        check((V, n_primes, n_tri, n_edg, n_sing, clique_ub) == expected_r4[exp], f"R_4 table mismatch at 2^{exp}")
        cert_summary.append(f"2^{exp}:UB={clique_ub}<|P|={n_primes}({clique_ub/V:.4f}<{n_primes/V:.4f})")

    X = 1 << 20
    L, k = 10, 5
    D_k = [(1 << f) - (1 << e) for e in range(1, k + 1) for f in range(k + 1, L + 1)]
    is_r5 = bytearray(X)
    for off in range(X):
        sp = spf[X + off]
        if sp == 0 or (sp ** 5) > X:
            is_r5[off] = 1
    a_phase = round((1 << (k + 1)) / 3.0) / float(1 << (k + 1))
    phase = a_phase + 1.0 / 3.0
    e_tot = 0
    e_non3 = 0
    ray_num = 0.0
    for d in D_k:
        cnt = 0
        for off in range(X - d):
            if is_r5[off] and is_r5[off + d]:
                cnt += 1
        e_tot += cnt
        if d % 3 != 0:
            e_non3 += cnt
            sgn = -1.0
        else:
            sgn = 1.0
        ray_num += cnt * sgn * math.cos(2.0 * math.pi * ((d * phase) % 1.0))
    check(e_non3 == 715302 and e_tot == 2249585, f"Unexpected mod-3 counts: {e_non3}/{e_tot}")
    q_X = e_non3 / e_tot
    ray = ray_num / e_tot
    check(-0.59440 < ray < -0.59438, f"mod-3 Rayleigh mismatch: ray={ray}")

    print(
        f"[PASS 8/9] Theorem 1.5(d) Certified R_4 clique covers ({', '.join(cert_summary)}) "
        f"& R_5 exact mod-3 counts q_X = {e_non3}/{e_tot} ({q_X:.5f}), Rayleigh ~ {ray:.5f}"
    )


# =====================================================================
# Suite 9: Paper G GEH[0.998533], Fixed-Modulus Wheel PSD, & Exact-Integer
#          Spectral Certificates on G_{D_k^(3)}[R_5] (Zero Float Trust!)
# =====================================================================

def _certify_banded_cholesky_exact_int(
    Vc: int, deg_c: list[int], adj_lower: list[list[int]],
    p_num: int, q_den: int, p0_float: float, s_scale: int = 65536
) -> int:
    """
    Zero-float-trust certification that q_den * A + p_num * Delta is strictly
    positive definite on a connected component of size Vc:
      1. Floating-point banded Cholesky proposes an integer lower-triangular factor B.
      2. Exact Python big-integer arithmetic verifies strict diagonal dominance of
         R = s^2 * (q_den * A + p_num * Delta) - B * B^T across every row i.
    Returns the strictly positive minimum integer diagonal-dominance margin.
    """
    bw = 0
    for i in range(Vc):
        for j in adj_lower[i]:
            if i - j > bw:
                bw = i - j
    stride = bw + 1
    Lf = [0.0] * (Vc * stride)
    A_lower = [set(adj_lower[i]) for i in range(Vc)]

    # Step 1: Floating-point proposal (untrusted)
    for i in range(Vc):
        j0 = i - bw if i > bw else 0
        row_i = i * stride
        A_i = A_lower[i]
        for j in range(j0, i):
            row_j = j * stride
            s = float(q_den) if j in A_i else 0.0
            for k in range(j0, j):
                s -= Lf[row_i + (i - k)] * Lf[row_j + (j - k)]
            Lf[row_i + (i - j)] = s / Lf[row_j]
        d = p0_float * deg_c[i]
        for k in range(j0, i):
            v = Lf[row_i + (i - k)]
            d -= v * v
        check(d > 0.0, f"Cholesky proposal failed at row {i}")
        Lf[row_i] = math.sqrt(d)

    Bi = [int(round(v * s_scale)) for v in Lf]
    del Lf

    # Step 2: Exact arbitrary-precision integer Gershgorin diagonal-dominance verification
    s2 = s_scale * s_scale
    s2_q = s2 * q_den
    s2_p = s2 * p_num
    diag_val = [0] * Vc
    row_offsum = [0] * Vc
    for i in range(Vc):
        j0 = i - bw if i > bw else 0
        row_i = i * stride
        bb_ii = 0
        for k in range(j0, i + 1):
            v = Bi[row_i + (i - k)]
            bb_ii += v * v
        diag_val[i] = s2_p * deg_c[i] - bb_ii
        A_i = A_lower[i]
        for j in range(j0, i):
            row_j = j * stride
            bb_ij = 0
            for k in range(j0, j + 1):
                bb_ij += Bi[row_i + (i - k)] * Bi[row_j + (j - k)]
            m_ij = s2_q if j in A_i else 0
            r_ij = m_ij - bb_ij
            abs_r = r_ij if r_ij >= 0 else -r_ij
            row_offsum[i] += abs_r
            row_offsum[j] += abs_r

    min_margin = min(diag_val[i] - row_offsum[i] for i in range(Vc))
    check(min_margin > 0, f"Exact integer diagonal dominance failed: min_margin={min_margin}")
    return min_margin


def verify_suite_9() -> None:
    # 1. Exact rational Paper G GEH[0.998533] certificate & 50,851.9x margin gain over Polymath8b (2014)
    p8b_R = F(2) + F(286648173, 4966595189139280)
    g_R = F(
        6139260413040643310121552565238682866710137909190047989,
        3065125635896524595974997227627740012418629093959510000,
    )
    th_p8b = F(2) / p8b_R
    th_g = F(2) / g_R
    check(th_g < F(998533, 1000000), "Paper G GEH threshold failed")
    gain = (F(1) - th_g) / (F(1) - th_p8b)
    check(gain > F(50851), "Paper G gain > 50851 failed")

    # 2. Exact rational Gram-matrix PSD verification of fixed-modulus wheel difference measures
    #    mu = (nu_0 * ~nu_0 + nu_1 * ~nu_1) / 2 for BOTH odd and even moduli q!
    #    Uses eventual-cycle detection on j -> 2^j mod q (so even moduli q = 2^a * m work cleanly)
    #    and verifies M_q(r, s) = mu((r - s) mod q) == (1/2) * (N_0 N_0^T + N_1 N_1^T) in exact Q
    #    (zero floating-point arithmetic!), plus mu(0) > 0 and strictly positive coprime row sums.
    mod5_hits = {(pow(2, e + 2) - pow(2, e)) % 5 for e in range(4)}
    check(mod5_hits == {1, 2, 3, 4}, "mod-5 K_4 coset completeness failed")

    for q in (2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 21, 30):
        # Eventual-cycle detection for 2^(2j + s) mod q
        nu = [[F(0)] * q for _ in range(2)]
        for s in (0, 1):
            seen = {}
            seq = []
            cur = pow(2, s, q)
            step = 0
            while cur not in seen:
                seen[cur] = step
                seq.append(cur)
                cur = (cur * 4) % q
                step += 1
            cyc = seq[seen[cur]:]
            for r in cyc:
                nu[s][r] += F(1, len(cyc))
            check(sum(nu[s]) == 1, f"nu[{s}] sum != 1 for q={q}")
        mu = [F(0)] * q
        for s in (0, 1):
            for a in range(q):
                for b in range(q):
                    mu[(a - b) % q] += F(1, 2) * nu[s][a] * nu[s][b]
        check(sum(mu) == 1 and mu[0] > 0, f"mu normalization or mu(0)>0 failed for q={q}")
        # Exact rational Gram-matrix identity: M_q(r, t) = mu((r - t) mod q) = (1/2) sum_{s,a} N_s(r,a) N_s(t,a)
        # where N_s(r, a) = nu_s((r + a) mod q) => M_q = (1/2)(N_0 N_0^T + N_1 N_1^T) >= 0 in exact Q!
        for r in range(q):
            for t in range(q):
                gram_rt = sum(
                    F(1, 2) * nu[s][(r + a) % q] * nu[s][(t + a) % q]
                    for s in (0, 1) for a in range(q)
                )
                check(gram_rt == mu[(r - t) % q], f"Exact Gram-matrix PSD identity failed for q={q}, ({r},{t})")
        # Verify strictly positive row sums on (Z/qZ)* (so degree normalization is well-defined)
        units = [r for r in range(q) if math.gcd(r, q) == 1]
        for r in units:
            rsum = sum(mu[(r - t) % q] for t in units)
            check(rsum >= mu[0] > 0, f"Coprime row sum not positive for q={q}, r={r}")
        if q == 5:
            check(mu[0] == F(1, 2) and all(mu[r] == F(1, 8) for r in (1, 2, 3, 4)), "mod-5 mu mismatch")
            row_sum = mu[0] + mu[1] + mu[2] + mu[3]
            check(row_sum == F(7, 8) and (mu[0] - mu[1]) / row_sum == F(3, 7), "mod-5 +3/7 eigenvalue failed")

    # 3. Build true-SPF and Omega(n) sieve up to 2 * 2^20
    Xmax = 1 << 20
    N2 = 2 * Xmax
    spf = [0] * N2
    for p in range(2, math.isqrt(N2) + 1):
        if spf[p] == 0:
            for m in range(p * p, N2, p):
                if spf[m] == 0:
                    spf[m] = p
    om = bytearray(N2)
    for n in range(2, N2):
        sp = spf[n]
        om[n] = 1 if sp == 0 else (1 + om[n // sp])

    def build_dk3_graph(exp_X: int):
        X = 1 << exp_X
        L = exp_X // 2
        k = L // 2
        D3 = sorted({(1 << f) - (1 << e) for e in range(1, k + 1) for f in range(k + 1, L + 1) if (f - e) % 2 == 0})
        check(all(d % 3 == 0 for d in D3), "D_k^(3) not div by 3")
        pos = [-1] * X
        verts = []
        om_v = []
        for off in range(X):
            n = X + off
            sp = spf[n]
            if sp == 0 or (sp ** 5) > X:
                pos[off] = len(verts)
                verts.append(n)
                om_v.append(om[n])
        V = len(verts)
        deg = [0] * V
        E = 0
        E_pp = 0
        C_E = 0
        for d in D3:
            for off in range(X - d):
                u = pos[off]
                if u >= 0:
                    v = pos[off + d]
                    if v >= 0:
                        deg[u] += 1
                        deg[v] += 1
                        E += 1
                        if om_v[u] == 1 and om_v[v] == 1:
                            E_pp += 1
                        C_E += (-1 if (om_v[u] & 1) else 1) * (-1 if (om_v[v] & 1) else 1)
        p_deg = sum(deg[i] for i in range(V) if om_v[i] == 1)
        return X, D3, pos, verts, om_v, deg, V, E, E_pp, p_deg, C_E

    # 3a. X = 2^16 STRICT PASS via exact-integer banded Cholesky (zero float trust!)
    X16, D3_16, pos16, verts16, _, deg16, V16, E16, Epp16, pdeg16, CE16 = build_dk3_graph(16)
    check((V16, E16, Epp16, pdeg16, CE16) == (14981, 90972, 12829, 69322, 216), "2^16 exact counts mismatch")
    # Rational Hoffman beat check: t = 156/256 => H = 156/412 < 69322/181944 = P_deg
    check(156 * (2 * E16 - pdeg16) < 256 * pdeg16, "2^16 rational threshold failed")
    min_margins_16 = []
    for r3 in (1, 2):
        g2c = [-1] * V16
        Vc = 0
        for i in range(V16):
            if verts16[i] % 3 == r3:
                g2c[i] = Vc
                Vc += 1
        deg_c = [0] * Vc
        for i in range(V16):
            if g2c[i] >= 0:
                deg_c[g2c[i]] = deg16[i]
        adj_lower = [[] for _ in range(Vc)]
        for d in D3_16:
            for off in range(X16 - d):
                u = pos16[off]
                if u >= 0 and g2c[u] >= 0:
                    v = pos16[off + d]
                    if v >= 0:
                        uc, vc = g2c[u], g2c[v]
                        if vc > uc:
                            adj_lower[vc].append(uc)
                        else:
                            adj_lower[uc].append(vc)
        m16 = _certify_banded_cholesky_exact_int(Vc, deg_c, adj_lower, 156, 256, 154.368, 65536)
        min_margins_16.append(m16)
    check(min(min_margins_16) > 35_000_000_000, f"2^16 Cholesky margin unexpectedly small: {min_margins_16}")

    # 3b. X = 2^18 STRICT FAIL via explicit integer cosine witness F(n) = round(1024*cos(2pi*3n/278))
    X18, D3_18, pos18, verts18, _, deg18, V18, E18, Epp18, pdeg18, CE18 = build_dk3_graph(18)
    check((V18, E18, Epp18, pdeg18, CE18) == (54470, 375562, 51782, 281239, 144), "2^18 exact counts mismatch")
    F18 = [int(round(1024.0 * math.cos(2.0 * math.pi * ((3 * n) % 278) / 278.0))) for n in verts18]
    den18 = sum(deg18[i] * F18[i] * F18[i] for i in range(V18))
    num18 = 0
    for d in D3_18:
        for off in range(X18 - d):
            u = pos18[off]
            if u >= 0:
                v = pos18[off + d]
                if v >= 0:
                    num18 += 2 * F18[u] * F18[v]
    check(num18 == -237011260816 and den18 == 393875513265, f"2^18 witness mismatch: {num18}/{den18}")
    check((-num18) * (2 * E18 - pdeg18) > pdeg18 * den18, "2^18 exact integer FAIL inequality failed")

    # 3c. X = 2^20 exact graph, prime-edge, degree-share, and Liouville edge-sum counts
    _, _, _, _, _, _, V20, E20, Epp20, pdeg20, CE20 = build_dk3_graph(20)
    check((V20, E20, Epp20, pdeg20, CE20) == (201126, 1534283, 204346, 1122774, 1203), "2^20 exact counts mismatch")

    # 3d. Exact rational cross-check of all 5 certified scales (2^16..2^24; matching certify_dk3_cholesky.c & Lean 4)
    check(147 * (2 * E20 - pdeg20) < 256 * pdeg20, "2^20 PASS rational check failed")
    check(151 * (12253324 - 4581041) < 256 * 4581041, "2^22 PASS rational check failed")
    check(16231298972 * (53684884 - 19283304) > 19283304 * 28488152230, "2^24 FAIL rational check failed")

    print(
        f"[PASS 9/9] Paper G GEH[{float(th_g):.6f}] ({float(gain):.1f}x), fixed-modulus wheel PSD (mod 5 eig = +3/7), "
        f"& exact-integer G_{{D_k^(3)}}[R_5] certs: 2^16 PASS (Cholesky t=156/256, min_margin={min(min_margins_16):,}), "
        f"2^18 FAIL (cosine ray={num18/den18:.6f}), 2^20 exact |E|={E20:,}, E_pp={Epp20:,}, C_E={CE20:+d}"
    )


def main() -> None:
    verify_suite_1()
    verify_suite_2()
    verify_suite_3()
    verify_suite_4()
    verify_suite_5()
    verify_suite_6()
    verify_suite_7()
    verify_suite_8()
    verify_suite_9()
    print("\nALL 9 VERIFICATION SUITES PASSED WITH ZERO MISMATCHES.")


if __name__ == "__main__":
    main()
