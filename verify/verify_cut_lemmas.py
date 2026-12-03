#!/usr/bin/env python3
"""
Pure-Stdlib Helper Verification Suite for the Cut Families and Structural Barrier
in "Certified 11/20 Exceptional-Set Bounds for the abc Conjecture".

Imports ONLY Python standard library modules. No external dependencies.

Scope caveat: these tests empirically check finite-range instances of the
elementary ingredients (CRT root counts, 2D primitive lattice bounds, thin
parallelogram containment, exact Parseval cross-energy, Dirichlet character
orthogonality, composite-modulus 2m-th moment bounds, MG/MD exhaustiveness,
and the D=1/2 barrier classification). They do
NOT constitute a formal proof of the asymptotic analytic/Diophantine theorems;
the exact Farkas LP verification lives in `verify_abc_certificate.py`.
"""

from __future__ import annotations

import math
import random
from itertools import product
from collections import Counter
from fractions import Fraction


def factorize(n: int) -> list[tuple[int, int]]:
    res: list[tuple[int, int]] = []
    d = 2
    tmp = n
    while d * d <= tmp:
        if tmp % d == 0:
            e = 0
            while tmp % d == 0:
                tmp //= d
                e += 1
            res.append((d, e))
        d += 1 if d == 2 else 2
    if tmp > 1:
        res.append((tmp, 1))
    return res


def root_count_mod_pe(k: int, p: int, e: int) -> int:
    if p == 2:
        if e == 1:
            return 1
        if e == 2:
            return math.gcd(k, 2)
        return math.gcd(k, 2) * math.gcd(k, 1 << (e - 2))
    return math.gcd(k, (p - 1) * (p ** (e - 1)))


def test_crt_root_bound() -> None:
    """Test 1: CRT bound #{x in (Z/MZ)* : x^k = a} <= 2 * k^omega(M) across M<=5000, k<=12."""
    # Exhaustive brute-force verification on small prime powers
    for p in (2, 3, 5, 7, 11, 13):
        for e in range(1, 5):
            pe = p**e
            if pe > 300:
                continue
            for k in (2, 3, 4, 5, 6, 8, 10, 12):
                counts: dict[int, int] = {}
                for x in range(1, pe):
                    if math.gcd(x, p) == 1:
                        y = pow(x, k, pe)
                        counts[y] = counts.get(y, 0) + 1
                assert max(counts.values()) == root_count_mod_pe(k, p, e)

    # Global CRT check across all M in [1, 5000] and k in [2, 12]
    checked = 0
    for M in range(1, 5001):
        facs = factorize(M)
        om = len(facs)
        for k in range(2, 13):
            total = 1
            for p, e in facs:
                total *= root_count_mod_pe(k, p, e)
            assert total <= 2 * (k**om)
            checked += 1
    print(f"[PASS] Test 1: CRT k-th power root bound <= 2*k^omega(M) ({checked} pairs + prime-power brute force).")


def test_minkowski_primitive_lattice() -> None:
    """Test 2: Primitive 2D congruence lattice bound N_zeta(U1, U2) <= 1 + 25*U1*U2/M."""
    rng = random.Random(20261203)
    worst = Fraction(0)
    cases = 0
    for M in list(range(2, 55)) + [101, 144, 210, 360, 509]:
        boxes = [(rng.randint(2, 90), rng.randint(2, 90)) for _ in range(6)]
        boxes += [(M // 2 + 1, M // 2 + 1), (30, 30)]
        lams = [rng.randint(1, M - 1) for _ in range(6)]
        for U1, U2 in boxes:
            for lam in lams:
                if math.gcd(lam, M) != 1:
                    continue
                cnt = 0
                for u2 in range(1, U2 + 1):
                    r = (lam * u2) % M
                    start = r if r >= 1 else M
                    for u1 in range(start, U1 + 1, M):
                        if math.gcd(u1, u2) == 1:
                            cnt += 1
                cases += 1
                area = Fraction(U1 * U2, M)
                if cnt >= 2:
                    worst = max(worst, (cnt - 1) / area)
                assert (cnt - 1) * M <= 25 * U1 * U2
    print(f"[PASS] Test 2: Minkowski 2D primitive lattice bound ({cases} boxes; max (cnt-1)/(U1*U2/M) = {worst} <= 25).")


def test_thin_parallelogram_containment() -> None:
    """Test 3: Archimedean thin-parallelogram containment |u_c - (D_b/D_c)^(1/k) u_b| <= 4*a*U_c/(k*X)."""
    checked = 0
    for k in range(1, 6):
        for X in (1000, 10000, 100000):
            rng = random.Random(202600 + k * 100 + X)
            for _ in range(200):
                b = rng.randint(X // 4, X)
                a = rng.randint(1, min(b, X // 10))
                c = b + a
                if c > 2 * X or math.gcd(a, b) != 1:
                    continue
                # Extract maximal k-th power factors
                def split_k(n: int) -> tuple[int, int]:
                    D, u = 1, 1
                    for p, e in factorize(n):
                        q, r = divmod(e, k)
                        u *= p**q
                        D *= p**r
                    return D, u

                Db, ub = split_k(b)
                Dc, uc = split_k(c)
                assert Db * ub**k == b and Dc * uc**k == c
                # Divide by uc: 1 - (b/c)^(1/k) <= 4a/(kX).
                # Raise the nonnegative lower bound on (b/c)^(1/k) to k.
                scale = k * X
                assert c * max(0, scale - 4 * a)**k <= b * scale**k
                checked += 1
    print(f"[PASS] Test 3: Archimedean thin-parallelogram containment verified on {checked} coprime triples (k=1..5).")


def test_prop_a3_and_three_regions() -> None:
    """Test 4: Exact Parseval cross-energy (Prop. A3) & exhaustive 3-region partition given b >= c."""
    def monomial_counts(bounds: list[int]) -> Counter[int]:
        counts: Counter[int] = Counter({1: 1})
        for idx, Xi in enumerate(bounds, start=1):
            nxt: Counter[int] = Counter()
            for val, mult in counts.items():
                for x in range(Xi, 2 * Xi):
                    nxt[val * (x**idx)] += mult
            counts = nxt
        return counts

    boxes = [([2, 3, 2], [2, 2, 2], 2), ([3, 2, 2], [4, 2, 2], 2), ([2, 2, 3], [5, 2, 2], 3)]
    for rb, sb, j in boxes:
        cr, cs = monomial_counts(rb), monomial_counts(sb)
        dr: Counter[int] = Counter()
        for v1, m1 in cr.items():
            for v2, m2 in cr.items():
                dr[v1 - v2] += m1 * m2
        energy = sum(n1 * n2 * dr.get(u1 - u2, 0) for u1, n1 in cs.items() for u2, n2 in cs.items())
        R, S = math.prod(rb), math.prod(sb)
        R0 = math.prod(rb[i - 1] for i in range(j, len(rb) + 1, j))
        sums = Counter()
        for v, mv in cr.items():
            for w, mw in cs.items():
                sums[v + w] += mv * mw
        assert energy == sum(mult**2 for mult in sums.values())
        assert energy * R0 < 12 * R * S * max(R, S)

    grid = [Fraction(i, 6) for i in range(13)]
    checked = 0
    for a in grid:
        for b in grid:
            for c in grid:
                if b < c or a + b + c > 2:
                    continue
                checked += 1
                in1, in2, in3 = (b <= a), (a <= b and c <= a), (a <= c)
                assert in1 or in2 or in3
                if in1:
                    assert max(a, b) == a and max(a, c) == a and max(b, c) == b
                if in2:
                    assert max(a, b) == b and max(a, c) == a and max(b, c) == b
                if in3:
                    assert max(a, b) == b and max(a, c) == c and max(b, c) == b
    print(f"[PASS] Test 4: Prop. A3 exact Parseval cross-energy & 3-region partition ({checked} rational triples).")


def test_dirichlet_character_moment() -> None:
    """Test 5: Exact Dirichlet character orthogonality & 2m-th moment identity on composite/prime-power moduli."""
    def character_phases(q: int) -> list[dict[int, Fraction]]:
        # Integer turns modulo 1 encode roots of unity without rounding.
        units = [u for u in range(q) if math.gcd(u, q) == 1]
        chars = [{u: Fraction(0) for u in units}]
        for p, e in factorize(q):
            pe = p**e
            if p == 2:
                factors = ([(pe-1, 2)] if e >= 2 else [])
                if e >= 3:
                    factors.append((5, 2**(e-2)))
            else:
                phi = (p-1) * p**(e-1)
                g = next(g for g in range(2, pe) if g % p and
                         all(pow(g, phi // l, pe) != 1 for l, _ in factorize(phi)))
                factors = [(g, phi)]
            coords = list(product(*(range(order) for _, order in factors)))
            logs = {math.prod(pow(g, x, pe) for (g, _), x in zip(factors, xs)) % pe: xs
                    for xs in coords}
            chars = [{u: (ch[u] + sum(Fraction(r*x, order) for r, x, (_, order)
                                      in zip(rs, logs[u % pe], factors))) % 1 for u in units}
                     for ch in chars for rs in coords]
        return chars

    checked = 0
    for q in (1, 7, 12, 15, 24, 32, 45):
        chars = character_phases(q)
        units = list(chars[0])
        assert len({tuple(ch[u] for u in units) for ch in chars}) == len(chars) == len(units)
        for ch in chars:
            assert all((ch[u] + ch[v]) % 1 == ch[u*v % q] for u in units for v in units)
        # Exact character sum at each unit. A full cycle of d-th roots
        # sums to zero for d > 1, and to one for d = 1.
        orth = {}
        for u in units:
            phases = Counter(ch[u] for ch in chars)
            d = len(phases)
            assert phases == {Fraction(j, d): len(chars) // d for j in range(d)}
            orth[u] = int(d == 1)
            assert orth[u] == int(u == 1 % q)
        for i, m, U in ((1, 2, 4), (2, 2, 4), (3, 2, 4), (2, 3, 3)):
            xs = [x for x in range(U, 2*U) if math.gcd(x, q) == 1]
            products = Counter(math.prod(tup) % q for tup in product(xs, repeat=m))
            # Expand the character moment before summing over characters.
            lhs = sum(c1*c2*orth[pow(n1 * pow(n2, -1, q), i, q)]
                      for n1, c1 in products.items() for n2, c2 in products.items())
            by_res = Counter()
            for n, count in products.items():
                by_res[pow(n, i, q)] += count
            assert lhs == sum(c*c for c in by_res.values())
            checked += 1
    print(f"[PASS] Test 5: Exact Dirichlet character 2m-th moment orthogonality ({checked} modulus/moment cases).")


def test_prop_a9_and_a10_rational_identities() -> None:
    """Test 6: Pure-Fraction exhaustiveness of Prop. A9 minimax collapse, LH dominance, and MG/MD guards."""
    rng = random.Random(20261203)
    # 1. Prop. A9 minimax collapse & LH 2-term dominance
    for _ in range(1000):
        A_lat = Fraction(rng.randint(0, 20), 10)
        B = Fraction(rng.randint(0, 20), 10)
        beta = Fraction(rng.randint(1, 20), 12)
        bal = (beta * A_lat + B) / (beta + 1)
        if A_lat >= B:
            assert bal >= B
        else:
            g_star = (B - A_lat) / (beta + 1)
            assert A_lat + g_star == bal and B - beta * g_star == bal

        u = Fraction(rng.randint(5, 20), 20)
        w_k = Fraction(rng.randint(0, int(u * 20)), 20)
        h_k = w_k + Fraction(rng.randint(0, 10), 20)
        qw = Fraction(rng.randint(0, 10), 20)
        assert qw + 2 * (u - w_k) + h_k >= qw + u

    # 2. MG guarded exhaustiveness across 2,000 random (u_i, q_sz, m_i, flags)
    for _ in range(2000):
        q_sz = Fraction(rng.randint(0, 30), 30)
        us = [Fraction(rng.randint(0, 15), 30) for _ in range(3)]
        ms = rng.choice([(3, 3, 3), (2, 4, 4), (2, 3, 6)])
        flags = [rng.choice(["le", "ge", "both"]) for _ in range(3)]
        exact_saving = sum(min(u, q_sz / m) for u, m in zip(us, ms))
        # Check that either some guard holds (negated halfspace satisfied) OR one of the tight terms bounds -exact_saving
        guard_hit = False
        for u, m, flg in zip(us, ms, flags):
            if flg == "le" and q_sz / m <= u:
                guard_hit = True
            if flg == "ge" and u <= q_sz / m:
                guard_hit = True
        if not guard_hit:
            # Every non-tight flag holds strictly in the asserted direction
            tight_idx = [idx for idx, flg in enumerate(flags) if flg == "both"]
            max_rhs = None
            for mask in range(1 << len(tight_idx)):
                val = Fraction(0)
                for idx, (u, m, flg) in enumerate(zip(us, ms, flags)):
                    if flg == "le":
                        val -= u
                    elif flg == "ge":
                        val -= q_sz / m
                    else:
                        bit = tight_idx.index(idx)
                        val -= u if ((mask >> bit) & 1) else (q_sz / m)
                if max_rhs is None or val > max_rhs:
                    max_rhs = val
            assert max_rhs == -exact_saving
    print("[PASS] Test 6: Prop. A9 minimax, LH 2-term dominance, and Prop. A10 MG exhaustiveness (3,000 exact Fraction checks).")


def test_half_barrier_classification() -> None:
    """Test 7: Exact classification of the 10 power triples with 1/(ka+1)+1/(kb+1)+1/(kc+1) = 1/2."""
    sols = []
    # 1/(ka+1) >= 1/6 => ka <= 5
    for ka in range(2, 6):
        # 1/(kb+1) >= (1/2 - 1/(ka+1))/2
        rem1 = Fraction(1, 2) - Fraction(1, ka + 1)
        max_kb = int(Fraction(2) / rem1) - 1
        for kb in range(ka, max_kb + 1):
            rem2 = rem1 - Fraction(1, kb + 1)
            if rem2 > 0 and rem2.numerator == 1:
                kc = rem2.denominator - 1
                if kc >= kb:
                    sols.append((ka, kb, kc))
    expected = [
        (2, 6, 41), (2, 7, 23), (2, 8, 17), (2, 9, 14), (2, 11, 11),
        (3, 4, 19), (3, 5, 11), (3, 7, 7), (4, 4, 9), (5, 5, 5),
    ]
    assert sols == expected, f"Mismatch: {sols}"
    sym_sols = [s for s in sols if s[0] == s[1] == s[2]]
    assert sym_sols == [(5, 5, 5)]
    # Check all D = 1/2 barrier relations at (5, 5, 5)
    a1 = a5 = b1 = b5 = c1 = c5 = Fraction(1, 6)
    a = a1 + a5
    b = b1 + b5
    c = c1 + c5
    assert a + b + c == Fraction(1)
    assert a1 + 5 * a5 == Fraction(1)
    assert min(a1, a5) + b == Fraction(1, 2)
    print(f"[PASS] Test 7: Exact 10-tuple classification of D=1/2 power vertices (unique symmetric vertex: (5,5,5)).")


def main() -> None:
    if not __debug__:
        raise SystemExit("Run the helper suite without -O so its test assertions execute.")
    test_crt_root_bound()
    test_minkowski_primitive_lattice()
    test_thin_parallelogram_containment()
    test_prop_a3_and_three_regions()
    test_dirichlet_character_moment()
    test_prop_a9_and_a10_rational_identities()
    test_half_barrier_classification()
    print("\nALL 7 ELEMENTARY HELPER TESTS PASSED.")


if __name__ == "__main__":
    main()
