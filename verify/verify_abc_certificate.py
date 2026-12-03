#!/usr/bin/env python3
"""
ZERO-TOLERANCE Pure-Stdlib Verifier for Exact Rational Farkas Certificates
of abc Exceptional-Set Upper Bounds N_lambda(X) << X^{D + eps}.

Uses only the Python standard library. NO scipy, NO numpy, NO sympy,
NO floating-point arithmetic anywhere in verification!

Implements ONLY the 5 cut families (`gon`, `cong`, `a4`, `a6c`,
`a8`) and 9 `a8` side modes (`A`, `B`, `LH`, `LM`, `SA`, `SB`, `SD1`,
`MD`, `MG`, including tail modulus `0 in Iq`) matching Sections 2-5 of paper.tex
as disjunctions of linear inequalities. The verifier checks the LP deductions;
its premises are the analytic bounds in the paper.

Usage:
  python verify/verify_abc_certificate.py                       # verifies main 11/20 certificate
  python verify/verify_abc_certificate.py --all                 # verifies all 10 lambda-curve certificates
  python verify/verify_abc_certificate.py path/to/cert.json.gz  # verifies a single certificate (.json or .json.gz)
"""

from __future__ import annotations

import argparse
import gzip
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

CANONICAL_REGIONS = ["a>=b>=c", "b>=a>=c", "b>=c>=a"]

# The claims in Table 2 are the verifier's input specification.
PUBLISHED_GRID = (
    (9, 11, 119, 250), (5, 6, 12, 25), (7, 8, 62, 125),
    (9, 10, 127, 250), (19, 20, 53, 100), (1, 1, 11, 20),
    (5, 4, 171, 250), (3, 2, 5, 6), (7, 4, 24, 25), (2, 1, 1, 1),
)
PUBLISHED_FILES = {
    f"cert_lam_{a}_{b}_D_{c}_{d}.json.gz": (Fraction(a, b), Fraction(c, d))
    for a, b, c, d in PUBLISHED_GRID
}

# (Original claim) -> (right endpoint, promised exponent). Only the radical
# budget RHS changes. The paper treats the zero-branch rows separately above 1.
INTERVAL_ENDPOINTS = {
    (Fraction(7, 8), Fraction(62, 125)): (Fraction(1229, 1398), Fraction(1, 2)),
    (Fraction(1), Fraction(11, 20)): (Fraction(88, 85), Fraction(3, 5)),
}


def require(condition: bool, message: str = "Invalid certificate parameter") -> None:
    if not condition:
        raise ValueError(message)


THETA_A4: dict[int, Fraction] = {
    2: Fraction(257, 625),
    3: Fraction(1, 3),
    4: Fraction(1, 3),
    **{m: Fraction(1, 4) for m in range(5, 13)},
}


def compute_and_verify_constants(max_m: int = 12) -> dict[int, Fraction]:
    """Compute exact rational RHO_A4[m] and algebraically verify (3.3)-(3.5) in exact Fractions."""
    rho_map: dict[int, Fraction] = {}
    scale = 10**6
    scale_sq = scale * scale
    for m in range(2, max_m + 1):
        s = math.isqrt(scale_sq // m)
        ub = Fraction(s, scale) if s * s * m == scale_sq else Fraction(s + 1, scale)
        require(m * ub * ub >= Fraction(1))

        if m == 2:
            rho = Fraction(442, 625)
        elif m == 3:
            rho = ub
        elif m == 4:
            rho = Fraction(1, 2)
        else:
            rho = ub / 2 + Fraction(1, 4)
        rho_map[m] = rho

        th = THETA_A4[m]
        require(Fraction(0) < th < Fraction(1, 2))
        require(Fraction(1, m) + Fraction(m - 1, m) * th <= rho)
        require(m * rho * rho >= Fraction(1))

        if m == 2:
            require(rho >= (Fraction(1) - th) / 2)
            A_2 = Fraction(3, 4)
            B_2 = rho - Fraction(1)
            C_2 = (rho - Fraction(1, 2)) ** 2

            def Q_2(t: Fraction) -> Fraction:
                return A_2 * t * t + B_2 * t + C_2

            t_star = -B_2 / (2 * A_2)
            min_Q = min(Q_2(th), Q_2(Fraction(1, 2)))
            if th <= t_star <= Fraction(1, 2):
                min_Q = min(min_Q, Q_2(t_star))
            require(min_Q >= 0, "Algebraic RHO_A4 verification failed at m=2")
        else:
            require(rho >= Fraction(1, 4))
            require(Fraction(m) * (rho - Fraction(1, 4)) ** 2 >= Fraction(1, 4))
            require(rho >= (Fraction(1) - th) / m)
            A_v = Fraction(1, m) + Fraction(1, m * m)
            B_v = Fraction(2 * rho, m) - Fraction(2, m * m) - Fraction(1, m)
            C_v = (rho - Fraction(1, m)) ** 2

            def Q_v(t: Fraction) -> Fraction:
                return A_v * t * t + B_v * t + C_v

            t_star_v = -B_v / (2 * A_v)
            min_Qv = min(Q_v(th), Q_v(Fraction(1, 2)))
            if th < t_star_v < Fraction(1, 2):
                min_Qv = min(min_Qv, Q_v(t_star_v))
            require(min_Qv >= 0, f"Algebraic RHO_A4 verification failed at m={m}")
    return rho_map


RHO_A4 = compute_and_verify_constants(12)


def build_base_system_exact(max_k: int, lam: Fraction) -> tuple[list[dict[int, Fraction]], list[Fraction], int, int]:
    idx_a, idx_b, idx_c = 3 * max_k, 3 * max_k + 1, 3 * max_k + 2
    idx_A, idx_B, idx_C = 3 * max_k + 3, 3 * max_k + 4, 3 * max_k + 5
    idx_D = 3 * max_k + 6
    idx_alpha = 3 * max_k + 7
    n_vars = 3 * max_k + 8

    rows: list[dict[int, Fraction]] = []
    rhs: list[Fraction] = []

    def add_le(coeffs: dict[int, Fraction], r: Fraction) -> None:
        rows.append({k: v for k, v in coeffs.items() if v != 0})
        rhs.append(r)

    # 1. a + b + c <= lam (Proposition 2.2(1))
    add_le({idx_a: Fraction(1), idx_b: Fraction(1), idx_c: Fraction(1)}, lam)
    # 2. b >= c sign-invariant radical symmetry breaking (Proposition 2.2(1))
    add_le({idx_c: Fraction(1), idx_b: Fraction(-1)}, Fraction(0))
    # 3. alpha <= 1 (Proposition 2.2(1))
    add_le({idx_alpha: Fraction(1)}, Fraction(1))

    # 4. Anatomic weight inequalities with (K+1)-full tail (Proposition 2.2(2))
    for s_idx, (k_idx, base) in enumerate([(idx_a, 0), (idx_b, max_k), (idx_c, 2 * max_k)]):
        d = {base + i: Fraction(1) for i in range(max_k)}
        d[k_idx] = Fraction(-1)
        add_le(d, Fraction(0))

        d2 = {k_idx: Fraction(max_k + 1)}
        for i in range(max_k):
            d2[base + i] = Fraction(-(max_k - i))
        if s_idx == 0:
            d2[idx_alpha] = Fraction(-1)
            add_le(d2, Fraction(0))
        else:
            add_le(d2, Fraction(1))

    # 5. Trivial bounds (Proposition 2.2(3))
    add_le({idx_D: Fraction(1), idx_b: Fraction(-1), idx_c: Fraction(-1)}, Fraction(0))
    add_le({idx_D: Fraction(1), idx_a: Fraction(-1), idx_c: Fraction(-1)}, Fraction(0))
    add_le({idx_D: Fraction(1), idx_a: Fraction(-1), idx_b: Fraction(-1)}, Fraction(0))

    # 6. Power-core lower bounds A, B, C >= sum_{j | i} s_i
    for k_idx, base in [(idx_A, 0), (idx_B, max_k), (idx_C, 2 * max_k)]:
        for j in range(2, max_k + 1):
            d = {k_idx: Fraction(-1)}
            for i in range(j, max_k + 1, j):
                d[base + i - 1] = Fraction(1)
            add_le(d, Fraction(0))

    # 7. (3,3,3)-Holder (Proposition 2.3(1))
    add_le(
        {
            idx_A: Fraction(1),
            idx_B: Fraction(1),
            idx_C: Fraction(1),
            idx_a: Fraction(-4),
            idx_b: Fraction(-4),
            idx_c: Fraction(-4),
            idx_D: Fraction(6),
        },
        Fraction(0),
    )

    # 8. (2,4,4)-Holder (Proposition 2.3(2))
    add_le({idx_D: Fraction(4), idx_B: Fraction(1), idx_C: Fraction(1), idx_a: Fraction(-2), idx_b: Fraction(-3), idx_c: Fraction(-3)}, Fraction(0))
    add_le({idx_D: Fraction(4), idx_A: Fraction(1), idx_C: Fraction(1), idx_a: Fraction(-3), idx_b: Fraction(-2), idx_c: Fraction(-3)}, Fraction(0))
    add_le({idx_D: Fraction(4), idx_A: Fraction(1), idx_B: Fraction(1), idx_a: Fraction(-3), idx_b: Fraction(-3), idx_c: Fraction(-2)}, Fraction(0))

    # 9. Zero-branching congruence linear cuts for lam <= 1 (Corollary 3.3)
    if lam <= Fraction(1):
        for k in range(1, max_k + 1):
            dc: dict[int, Fraction] = {idx_a: Fraction(-1), idx_b: Fraction(-1), idx_c: Fraction(-1), idx_D: Fraction(1)}
            dc[k - 1] = dc.get(k - 1, Fraction(0)) + Fraction(1)
            dc[max_k + k - 1] = dc.get(max_k + k - 1, Fraction(0)) + Fraction(1)
            dc[2 * max_k] = dc.get(2 * max_k, Fraction(0)) + Fraction(1)
            add_le(dc, Fraction(0))

            db: dict[int, Fraction] = {idx_a: Fraction(-1), idx_b: Fraction(-1), idx_c: Fraction(-1), idx_D: Fraction(1)}
            db[k - 1] = db.get(k - 1, Fraction(0)) + Fraction(1)
            db[max_k] = db.get(max_k, Fraction(0)) + Fraction(1)
            db[2 * max_k + k - 1] = db.get(2 * max_k + k - 1, Fraction(0)) + Fraction(1)
            add_le(db, Fraction(0))

            da: dict[int, Fraction] = {idx_a: Fraction(-1), idx_b: Fraction(-1), idx_c: Fraction(-1), idx_D: Fraction(1)}
            da[0] = da.get(0, Fraction(0)) + Fraction(1)
            da[max_k + k - 1] = da.get(max_k + k - 1, Fraction(0)) + Fraction(1)
            da[2 * max_k + k - 1] = da.get(2 * max_k + k - 1, Fraction(0)) + Fraction(1)
            add_le(da, Fraction(0))

    return rows, rhs, n_vars, idx_D


def region_rows_exact(region_name: str, max_k: int) -> tuple[list[dict[int, Fraction]], list[Fraction]]:
    """Exhaustive 3-region partition given b >= c plus the 6 linear Proposition 2.3(3) inequalities."""
    idx_a, idx_b, idx_c = 3 * max_k, 3 * max_k + 1, 3 * max_k + 2
    idx_A, idx_B, idx_C = 3 * max_k + 3, 3 * max_k + 4, 3 * max_k + 5
    idx_D = 3 * max_k + 6

    extra_rows: list[dict[int, Fraction]] = []
    if region_name == "a>=b>=c":
        extra_rows.append({idx_b: Fraction(1), idx_a: Fraction(-1)})
        m_ab, m_ac, m_bc = idx_a, idx_a, idx_b
    elif region_name == "b>=a>=c":
        extra_rows.append({idx_a: Fraction(1), idx_b: Fraction(-1)})
        extra_rows.append({idx_c: Fraction(1), idx_a: Fraction(-1)})
        m_ab, m_ac, m_bc = idx_b, idx_a, idx_b
    elif region_name == "b>=c>=a":
        extra_rows.append({idx_a: Fraction(1), idx_c: Fraction(-1)})
        m_ab, m_ac, m_bc = idx_b, idx_c, idx_b
    else:
        raise ValueError(f"Unknown region {region_name}")

    for mx, R0 in [(m_ab, idx_A), (m_ab, idx_B), (m_ac, idx_A), (m_ac, idx_C), (m_bc, idx_B), (m_bc, idx_C)]:
        d: dict[int, Fraction] = {
            idx_D: Fraction(2),
            idx_a: Fraction(-1),
            idx_b: Fraction(-1),
            idx_c: Fraction(-1),
            R0: Fraction(1),
        }
        d[mx] = d.get(mx, Fraction(0)) - Fraction(1)
        extra_rows.append({k: v for k, v in d.items() if v != 0})

    return extra_rows, [Fraction(0)] * len(extra_rows)


def validate_and_branch(
    cut: list, max_k: int
) -> tuple[tuple[dict[int, Fraction], Fraction], tuple[dict[int, Fraction], Fraction]]:
    """Reconstruct exact 2-branch rows for Proposition 3.2 (`gon` and `cong`)."""
    ctype, k_pow, mod_side, (I1, I2, I3) = cut
    require(type(mod_side) is int)
    require(ctype in ("gon", "cong"), f"Invalid cut type {ctype}")
    require(type(k_pow) is int and 1 <= k_pow <= max_k)
    if ctype == "gon":
        require(k_pow == 1 and mod_side == -1)
    else:
        require(k_pow >= 2 and mod_side in (0, 1, 2))
        for s, Iset in enumerate((I1, I2, I3)):
            if s != mod_side:
                for i in Iset:
                    require(i % k_pow == 0, f"Invalid non-divisible index {i} for k={k_pow} on side {s}")
    for Iset in (I1, I2, I3):
        require(isinstance(Iset, list) and len(Iset) == len(set(Iset)))
        for i in Iset:
            require(type(i) is int and 1 <= i <= max_k)

    idx_a, idx_b, idx_c = 3 * max_k, 3 * max_k + 1, 3 * max_k + 2
    idx_D = 3 * max_k + 6

    r0: dict[int, Fraction] = {idx_a: Fraction(-1), idx_b: Fraction(-1), idx_c: Fraction(-1), idx_D: Fraction(1)}
    r1: dict[int, Fraction] = {idx_a: Fraction(-1), idx_b: Fraction(-1), idx_c: Fraction(-1), idx_D: Fraction(1)}
    for s, Iset in enumerate((I1, I2, I3)):
        base = s * max_k
        for i in Iset:
            r0[base + i - 1] = r0.get(base + i - 1, Fraction(0)) + Fraction(1)
            c2 = Fraction(-(i - 1)) if (ctype == "gon" or s == mod_side) else Fraction(-(Fraction(i, k_pow) - 1))
            if c2 != 0:
                r1[base + i - 1] = r1.get(base + i - 1, Fraction(0)) + c2

    return ({k: v for k, v in r0.items() if v != 0}, Fraction(0)), (
        {k: v for k, v in r1.items() if v != 0},
        Fraction(-1),
    )


def validate_and_multi_branch(cut: list, max_k: int) -> list[tuple[dict[int, Fraction], Fraction]]:
    """Reconstruct exact branch rows for Propositions 3.4 (`a4`), 3.6 (`a6c`), and 4.1-5.2 (`a8`)."""
    ctype = cut[0]
    idx_a, idx_b, idx_c = 3 * max_k, 3 * max_k + 1, 3 * max_k + 2
    idx_D = 3 * max_k + 6
    idx_alpha = 3 * max_k + 7

    if ctype == "a4":
        _, k_pow, m_pow, mod_side, (I0, I1, I2) = cut
        require(type(k_pow) is int and 2 <= k_pow <= max_k)
        require(type(m_pow) is int and 2 <= m_pow <= max_k and m_pow in RHO_A4)
        require(type(mod_side) is int and mod_side in (0, 1, 2))
        sets = (I0, I1, I2)
        require(len(sets[mod_side]) >= 1)
        for s, Iset in enumerate(sets):
            require(isinstance(Iset, list) and len(Iset) == len(set(Iset)))
            div = m_pow if s == mod_side else k_pow
            for i in Iset:
                require(type(i) is int and 1 <= i <= max_k and i % div == 0)

        rho = RHO_A4[m_pow]
        r0: dict[int, Fraction] = {idx_D: Fraction(1), idx_a: Fraction(-1), idx_b: Fraction(-1), idx_c: Fraction(-1)}
        r1: dict[int, Fraction] = {idx_D: Fraction(1), idx_a: Fraction(-1), idx_b: Fraction(-1), idx_c: Fraction(-1)}
        for sd, Iset in enumerate(sets):
            for i in Iset:
                r0[sd * max_k + i - 1] = r0.get(sd * max_k + i - 1, Fraction(0)) + Fraction(1)
                u_c = Fraction(i, 1) if sd == mod_side else Fraction(i, k_pow)
                coef = Fraction(1) - rho * u_c
                if coef != 0:
                    r1[sd * max_k + i - 1] = r1.get(sd * max_k + i - 1, Fraction(0)) + coef
        out = [
            ({k: v for k, v in r0.items() if v != 0}, Fraction(0)),
            ({k: v for k, v in r1.items() if v != 0}, -rho),
        ]
        # Legacy optional 3rd branch (strictly weaker relaxation; 2-branch bound already holds unconditionally)
        if k_pow == 2 and mod_side != 2:
            r, s = [u for u in (0, 1, 2) if u != mod_side]
            r2: dict[int, Fraction] = {idx_D: Fraction(1), idx_a + r: Fraction(-1), idx_a + s: Fraction(-1)}
            for i in range(1, max_k + 1, 2):
                r2[r * max_k + i - 1] = Fraction(1, 2)
                r2[s * max_k + i - 1] = Fraction(1, 2)
            out.append(({k: v for k, v in r2.items() if v != 0}, Fraction(0)))
        return out

    elif ctype == "a6c":
        _, t, dom = cut
        require(len(cut) == 3)
        require(type(t) is int and t in (0, 1, 2))
        require(type(dom) is int and dom in (0, 1, 2) and dom != t)
        r, s = [u for u in (0, 1, 2) if u != t]
        idx_A = 3 * max_k + 3
        b0 = {idx_D: Fraction(2), idx_a: Fraction(-1), idx_b: Fraction(-1), idx_c: Fraction(-1)}
        b1 = {
            idx_D: Fraction(2),
            idx_a + t: Fraction(-1),
            idx_a + r: Fraction(-2),
            idx_a + s: Fraction(-2),
            idx_A + dom: Fraction(2),
        }
        return [(b0, Fraction(0)), (b1, Fraction(0))]

    elif ctype == "a8":
        require(len(cut) == 5)
        _, t, Iq, mr, ms = cut
        require(type(t) is int and t in (0, 1, 2))
        require(isinstance(Iq, list) and len(Iq) >= 1 and len(Iq) == len(set(Iq)))
        for i in Iq:
            require(type(i) is int and 0 <= i <= max_k)

        def validate_mode(mt: list) -> None:
            require(isinstance(mt, list) and len(mt) >= 1)
            mode = mt[0]
            if mode in ("A", "B"):
                require(len(mt) == 1)
            elif mode in ("LH", "LM"):
                require(len(mt) == 3)
                k, Ik = mt[1], mt[2]
                require(type(k) is int and 1 <= k <= max_k)
                require(isinstance(Ik, list) and len(Ik) >= 1 and len(Ik) == len(set(Ik)))
                for i in Ik:
                    require(type(i) is int and 1 <= i <= max_k and i % k == 0)
            elif mode == "SA":
                require(len(mt) == 3)
                k, Ik = mt[1], mt[2]
                require(type(k) is int and 1 <= k <= max_k)
                require(isinstance(Ik, list) and len(Ik) >= 1 and len(Ik) == len(set(Ik)))
                for i in Ik:
                    require(type(i) is int and 1 <= i <= max_k and i % k == 0)
                require(max(i // k for i in Ik) == 1)
            elif mode == "SB":
                require(len(mt) == 4)
                k, Ik, j_v = mt[1], mt[2], mt[3]
                require(type(k) is int and 1 <= k <= max_k)
                require(isinstance(Ik, list) and len(Ik) >= 1 and len(Ik) == len(set(Ik)))
                for i in Ik:
                    require(type(i) is int and 1 <= i <= max_k and i % k == 0)
                require(type(j_v) is int and (j_v == 0 or 2 <= j_v <= max_k))
                m_max = max(i // k for i in Ik)
                require(Fraction(3, 2) / m_max + Fraction(k, 2) - 1 > 0)
            elif mode == "SD1":
                require(len(mt) == 5)
                k, Ik, j_v, j_q = mt[1], mt[2], mt[3], mt[4]
                require(type(k) is int and 1 <= k <= max_k)
                require(isinstance(Ik, list) and len(Ik) >= 1 and len(Ik) == len(set(Ik)))
                for i in Ik:
                    require(type(i) is int and 1 <= i <= max_k and i % k == 0)
                require(type(j_v) is int and (j_v == 0 or 2 <= j_v <= max_k))
                require(type(j_q) is int and 2 <= j_q <= max_k)
                require(any(i >= 1 and i % j_q == 0 for i in Iq), f"No element of Iq={Iq} divisible by j_q={j_q}")
                m_max = max(i // k for i in Ik)
                require(Fraction(5, 4) / m_max + Fraction(3 * k, 4) - 1 > 0)
            elif mode == "MD":
                require(len(mt) == 2)
                pairs = mt[1]
                require(isinstance(pairs, list) and 1 <= len(pairs) <= 4)
                seen_i: set[int] = set()
                budget = Fraction(0)
                for item in pairs:
                    require(isinstance(item, list) and len(item) == 2)
                    i1, m_val = item
                    require(type(i1) is int and 1 <= i1 <= max_k and i1 not in seen_i)
                    require(type(m_val) is int and 1 <= m_val <= 12)
                    seen_i.add(i1)
                    budget += Fraction(1, m_val)
                require(budget <= Fraction(1), f"MD Holder budget {budget} > 1")
            elif mode == "MG":
                require(len(mt) == 2)
                items = mt[1]
                require(isinstance(items, list) and 1 <= len(items) <= 4)
                seen_i = set()
                budget = Fraction(0)
                for item in items:
                    require(isinstance(item, list) and len(item) == 3)
                    i1, m_val, flg = item
                    require(type(i1) is int and 1 <= i1 <= max_k and i1 not in seen_i)
                    require(type(m_val) is int and 1 <= m_val <= 12)
                    require(flg in ("le", "ge", "both"))
                    seen_i.add(i1)
                    budget += Fraction(1, m_val)
                require(budget <= Fraction(1), f"MG Holder budget {budget} > 1")
            else:
                raise ValueError(f"Unsupported a8 mode: {mt}")

        validate_mode(mr)
        validate_mode(ms)

        r, s = [u for u in (0, 1, 2) if u != t]
        idx_A = 3 * max_k + 3

        def w_terms(u: int, mt: list) -> tuple[list[tuple[dict[int, Fraction], Fraction]], list[tuple[dict[int, Fraction], Fraction]]]:
            mode = mt[0]
            use_alp = (u == 0 or t == 0)
            guards: list[tuple[dict[int, Fraction], Fraction]] = []

            def add_qw(d: dict[int, Fraction], sc: Fraction) -> None:
                for i in Iq:
                    if i == 0:
                        d[idx_a + t] = d.get(idx_a + t, Fraction(0)) + sc
                        for j in range(1, max_k + 1):
                            d[t * max_k + j - 1] = d.get(t * max_k + j - 1, Fraction(0)) - sc
                    else:
                        d[t * max_k + i - 1] = d.get(t * max_k + i - 1, Fraction(0)) + sc

            def add_qsz(d: dict[int, Fraction], sc: Fraction) -> Fraction:
                c_q = Fraction(0)
                for i in Iq:
                    if i == 0:
                        if t == 0:
                            d[idx_alpha] = d.get(idx_alpha, Fraction(0)) + sc
                        else:
                            c_q += sc
                        for j in range(1, max_k + 1):
                            d[t * max_k + j - 1] = d.get(t * max_k + j - 1, Fraction(0)) - sc * Fraction(j)
                    else:
                        d[t * max_k + i - 1] = d.get(t * max_k + i - 1, Fraction(0)) + sc * Fraction(i)
                return c_q

            def add_q0(d: dict[int, Fraction], j_q: int, sc: Fraction) -> None:
                for i in Iq:
                    if i >= 1 and i % j_q == 0:
                        d[t * max_k + i - 1] = d.get(t * max_k + i - 1, Fraction(0)) + sc

            def add_u0_rem(d: dict[int, Fraction], Ik_set: set[int], j_v: int, sc: Fraction) -> None:
                if j_v < 2:
                    return
                for i in range(1, max_k + 1):
                    if i not in Ik_set and i % j_v == 0:
                        d[u * max_k + i - 1] = d.get(u * max_k + i - 1, Fraction(0)) + sc

            def add_Nm(d: dict[int, Fraction], sc: Fraction) -> Fraction:
                add_qw(d, sc)
                c_q = add_qsz(d, -sc)
                if use_alp:
                    d[idx_alpha] = d.get(idx_alpha, Fraction(0)) + sc
                    return c_q
                return sc + c_q

            t_diag: dict[int, Fraction] = {idx_a + u: Fraction(1)}
            add_qw(t_diag, Fraction(1))

            if mode == "A":
                return guards, [(t_diag, Fraction(0)), ({idx_a + u: Fraction(2)}, Fraction(0))]
            if mode == "B":
                t2: dict[int, Fraction] = {idx_a + u: Fraction(3, 2), idx_A + u: Fraction(-1, 2)}
                c2 = add_Nm(t2, Fraction(1, 2))
                return guards, [(t_diag, Fraction(0)), (t2, c2)]
            if mode == "LH":
                _, k, Ik = mt
                t_lat: dict[int, Fraction] = {idx_a + u: Fraction(2)}
                add_qw(t_lat, Fraction(1))
                c_lat = add_qsz(t_lat, Fraction(-1))
                for i in Ik:
                    t_lat[u * max_k + i - 1] = t_lat.get(u * max_k + i - 1, Fraction(0)) + Fraction(-2) + Fraction(2 * i, k)
                t2 = {idx_a + u: Fraction(2)}
                add_qw(t2, Fraction(1))
                for i in Ik:
                    t2[u * max_k + i - 1] = t2.get(u * max_k + i - 1, Fraction(0)) + Fraction(-2) + Fraction(i, k)
                return guards, [(t2, Fraction(0)), (t_lat, c_lat)]
            if mode == "LM":
                _, k, Ik = mt
                t_lat = {idx_a + u: Fraction(2)}
                add_qw(t_lat, Fraction(1))
                c_lat = add_qsz(t_lat, Fraction(-1))
                for i in Ik:
                    t_lat[u * max_k + i - 1] = t_lat.get(u * max_k + i - 1, Fraction(0)) + Fraction(-2) + Fraction(2 * i, k)
                t2 = {idx_a + u: Fraction(2)}
                add_qw(t2, Fraction(1))
                c2 = add_qsz(t2, Fraction(-1, k))
                for i in Ik:
                    t2[u * max_k + i - 1] = t2.get(u * max_k + i - 1, Fraction(0)) + Fraction(-2)
                if use_alp:
                    t2[idx_alpha] = t2.get(idx_alpha, Fraction(0)) + Fraction(1, k)
                else:
                    c2 += Fraction(1, k)
                return guards, [(t_diag, Fraction(0)), (t2, c2), (t_lat, c_lat)]
            if mode in ("SA", "SB", "SD1"):
                k, Ik = mt[1], mt[2]
                Ik_set = set(Ik)
                m_max = max(i // k for i in Ik)
                inv_m = Fraction(1, m_max)
                Alat: dict[int, Fraction] = {idx_a + u: Fraction(2)}
                add_qw(Alat, Fraction(1))
                for i in Ik:
                    Alat[u * max_k + i - 1] = Alat.get(u * max_k + i - 1, Fraction(0)) - Fraction(2)
                t_lat = dict(Alat)
                c_lat = add_qsz(t_lat, Fraction(-1))
                for i in Ik:
                    t_lat[u * max_k + i - 1] = t_lat.get(u * max_k + i - 1, Fraction(0)) + Fraction(2 * i, k)
                if mode == "SA":
                    beta = Fraction(1)
                    B_d: dict[int, Fraction] = {idx_a + u: Fraction(2)}
                    B_c = Fraction(0)
                elif mode == "SB":
                    j_v = mt[3]
                    beta = Fraction(3, 2) * inv_m + Fraction(k, 2) - Fraction(1)
                    B_d = {idx_a + u: Fraction(3, 2)}
                    add_u0_rem(B_d, Ik_set, j_v, Fraction(-1, 2))
                    B_c = add_Nm(B_d, Fraction(1, 2))
                else:
                    j_v, j_q = mt[3], mt[4]
                    beta = Fraction(5, 4) * inv_m + Fraction(3 * k, 4) - Fraction(1)
                    B_d = {idx_a + u: Fraction(5, 4)}
                    add_u0_rem(B_d, Ik_set, j_v, Fraction(-1, 4))
                    B_c = add_Nm(B_d, Fraction(3, 4))
                    add_q0(B_d, j_q, Fraction(-1, 4))
                bal_d: dict[int, Fraction] = {}
                wA = beta / (beta + 1)
                wB = Fraction(1) / (beta + 1)
                for kk, vv in Alat.items():
                    bal_d[kk] = bal_d.get(kk, Fraction(0)) + wA * vv
                for kk, vv in B_d.items():
                    bal_d[kk] = bal_d.get(kk, Fraction(0)) + wB * vv
                bal_c = wB * B_c
                return guards, [(t_diag, Fraction(0)), (t_lat, c_lat), (bal_d, bal_c)]
            if mode == "MD":
                pairs = mt[1]
                terms_md: list[tuple[dict[int, Fraction], Fraction]] = []
                for mask in range(1 << len(pairs)):
                    d_md: dict[int, Fraction] = {idx_a + u: Fraction(2)}
                    add_qw(d_md, Fraction(1))
                    c_md = Fraction(0)
                    for b_bit, (i1, m_val) in enumerate(pairs):
                        if (mask >> b_bit) & 1:
                            d_md[u * max_k + i1 - 1] = d_md.get(u * max_k + i1 - 1, Fraction(0)) - Fraction(1)
                        else:
                            c_md += add_qsz(d_md, Fraction(-1, m_val))
                    terms_md.append((d_md, c_md))
                return guards, terms_md
            if mode == "MG":
                items = mt[1]
                tight_mg: list[tuple[int, int]] = []
                nontight_mg: list[tuple[int, int, str]] = []
                for i1, m_val, flg in items:
                    if flg == "both":
                        tight_mg.append((i1, m_val))
                    else:
                        nontight_mg.append((i1, m_val, flg))
                        g_mg: dict[int, Fraction] = {}
                        if flg == "le":
                            g_mg[u * max_k + i1 - 1] = Fraction(-1)
                            c_g = add_qsz(g_mg, Fraction(1, m_val))
                        else:
                            g_mg[u * max_k + i1 - 1] = Fraction(1)
                            c_g = add_qsz(g_mg, Fraction(-1, m_val))
                        guards.append(({k: v for k, v in g_mg.items() if v != 0}, -c_g))
                terms_mg: list[tuple[dict[int, Fraction], Fraction]] = []
                for mask in range(1 << len(tight_mg)):
                    d_mg: dict[int, Fraction] = {idx_a + u: Fraction(2)}
                    add_qw(d_mg, Fraction(1))
                    c_mg = Fraction(0)
                    for i1, m_val, flg in nontight_mg:
                        if flg == "le":
                            d_mg[u * max_k + i1 - 1] = d_mg.get(u * max_k + i1 - 1, Fraction(0)) - Fraction(1)
                        else:
                            c_mg += add_qsz(d_mg, Fraction(-1, m_val))
                    for b_bit, (i1, m_val) in enumerate(tight_mg):
                        if (mask >> b_bit) & 1:
                            d_mg[u * max_k + i1 - 1] = d_mg.get(u * max_k + i1 - 1, Fraction(0)) - Fraction(1)
                        else:
                            c_mg += add_qsz(d_mg, Fraction(-1, m_val))
                    terms_mg.append((d_mg, c_mg))
                return guards, terms_mg
            raise ValueError(f"Unsupported a8 mode: {mode}")

        gr, tr = w_terms(r, mr)
        gs, ts = w_terms(s, ms)
        out = list(gr) + list(gs)
        for dr, cr in tr:
            for ds, cs in ts:
                row: dict[int, Fraction] = {idx_D: Fraction(2)}
                for k, v in dr.items():
                    row[k] = row.get(k, Fraction(0)) - v
                for k, v in ds.items():
                    row[k] = row.get(k, Fraction(0)) - v
                out.append(({k: v for k, v in row.items() if v != 0}, cr + cs))
        return out

    raise ValueError(f"Unknown multi_branch cut type: {ctype}")


def verify_tree_under_base(
    tree: dict,
    rows: list[dict[int, Fraction]],
    rhs: list[Fraction],
    n_vars: int,
    idx_D: int,
    max_k: int,
    D_target: Fraction,
    cuts: Counter, modes: Counter, tail_modes: Counter,
    shifted_claim: tuple[Fraction, Fraction] | None = None,
) -> tuple[int, int, int, Fraction]:
    leaves = 0
    branches = 0
    max_depth = 0
    worst_leaf_bound = Fraction(-1)

    def walk(node: dict, depth: int) -> None:
        nonlocal leaves, branches, max_depth, worst_leaf_bound
        if depth > max_depth:
            max_depth = depth
        ntype = node["type"]
        if ntype in ("branch", "multi_branch"):
            cut = node["cut"]
            cuts[cut[0]] += 1
            if cut[0] == "a8":
                side_modes = [mode[0] for mode in cut[3:]]
                modes.update(side_modes)
                if 0 in cut[2]:
                    tail_modes.update(side_modes)
        if ntype == "leaf":
            leaves += 1
            ATy = [Fraction(0)] * n_vars
            bTy = Fraction(0)
            budget_multiplier = Fraction(0)
            m = len(rows)
            seen = set()
            for row_id, num, den in node["y"]:
                require(type(row_id) is int and 0 <= row_id < m)
                require(row_id not in seen)
                seen.add(row_id)
                require(type(num) is int and type(den) is int and den > 0)
                yi = Fraction(num, den)
                require(yi >= 0, "Negative dual multiplier")
                if row_id == 0:  # a+b+c <= lambda is the first base row
                    budget_multiplier = yi
                bTy += yi * rhs[row_id]
                for j, aij in rows[row_id].items():
                    ATy[j] += yi * aij

            for j, coefficient in enumerate(ATy):
                required = int(j == idx_D)
                if coefficient < required:
                    raise ValueError(f"Exact dual failure at var {j}: {coefficient} < {required}")
            if bTy > D_target:
                raise ValueError(f"Leaf bound {bTy} exceeds target {D_target}")
            if shifted_claim is not None:
                delta_lambda, endpoint_target = shifted_claim
                shifted = bTy + delta_lambda * budget_multiplier
                if shifted > endpoint_target:
                    raise ValueError(f"Shifted leaf bound {shifted} exceeds {endpoint_target}")
            if bTy > worst_leaf_bound:
                worst_leaf_bound = bTy
        elif ntype == "branch":
            branches += 1
            (r0, rhs0), (r1, rhs1) = validate_and_branch(node["cut"], max_k=max_k)
            rows.append(r0)
            rhs.append(rhs0)
            walk(node["left"], depth + 1)
            rows.pop()
            rhs.pop()

            rows.append(r1)
            rhs.append(rhs1)
            walk(node["right"], depth + 1)
            rows.pop()
            rhs.pop()
        elif ntype == "multi_branch":
            branches += 1
            branch_list = validate_and_multi_branch(node["cut"], max_k=max_k)
            children = node["children"]
            require(len(children) == len(branch_list), f"Expected {len(branch_list)} children for {node['cut'][0]}, got {len(children)}")
            for (rb, rhsb), child in zip(branch_list, children):
                rows.append(rb)
                rhs.append(rhsb)
                walk(child, depth + 1)
                rows.pop()
                rhs.pop()
        else:
            raise ValueError(f"Unknown node type: {ntype}")

    walk(tree, 0)
    return leaves, branches, max_depth, worst_leaf_bound


def load_cert_json(cert_path: Path) -> dict:
    if cert_path.suffix == ".gz":
        return json.loads(gzip.decompress(cert_path.read_bytes()).decode("utf-8"))
    return json.loads(cert_path.read_text(encoding="utf-8"))


def positive_ratio(pair: list) -> Fraction:
    require(isinstance(pair, list) and len(pair) == 2 and
            all(type(n) is int and n > 0 for n in pair), "Expected a positive rational pair")
    return Fraction(*pair)


def verify_certificate(cert_path: Path, expected=None, manifest_entry=None) -> None:
    data = load_cert_json(cert_path)
    require(data["type"] == "regions", "Expected a regional certificate")
    D_target = positive_ratio(data["D_target"])
    max_k = data["max_k"]
    require(type(max_k) is int and max_k == 10, "The paper uses K = 10")
    lam = positive_ratio(data["lambda"])
    if expected is None:
        expected = PUBLISHED_FILES.get(cert_path.name)
    if expected is not None:
        require((lam, D_target) == expected, "Certificate header differs from the published claim")
    endpoint = INTERVAL_ENDPOINTS.get((lam, D_target))
    shifted_claim = (endpoint[0] - lam, endpoint[1]) if endpoint else None
    cuts, modes, tail_modes = Counter(), Counter(), Counter()

    base_rows, base_rhs, n_vars, idx_D = build_base_system_exact(max_k=max_k, lam=lam)

    reg_entries = data["regions"]
    reg_names = [entry["name"] for entry in reg_entries]
    require(reg_names == CANONICAL_REGIONS, f"Expected exhaustive canonical regions {CANONICAL_REGIONS}, got {reg_names}")
    total_leaves = 0
    total_branches = 0
    overall_depth = 0
    worst = Fraction(-1)
    for entry in reg_entries:
        r_rows, r_rhs = region_rows_exact(entry["name"], max_k)
        lv, br, dp, w = verify_tree_under_base(
            entry["tree"],
            list(base_rows) + r_rows,
            list(base_rhs) + r_rhs,
            n_vars,
            idx_D,
            max_k,
            D_target,
            cuts, modes, tail_modes, shifted_claim,
        )
        require((lv, dp) == (entry["leaves"], entry["max_depth"]), "Incorrect region census")
        total_leaves += lv
        total_branches += br
        overall_depth = max(overall_depth, dp)
        worst = max(worst, w)

    if manifest_entry is not None:
        actual = (total_leaves, total_branches, overall_depth, worst, cuts, modes, tail_modes)
        recorded = (manifest_entry["leaves"], manifest_entry["branches"], manifest_entry["max_depth"],
                    Fraction(manifest_entry["worst_leaf"]), manifest_entry["cuts"],
                    manifest_entry["a8_modes"], manifest_entry["a8_tailq_modes"])
        require(actual == recorded, f"Manifest census mismatch for {cert_path.name}")
    print(
        f"[EXACT PASS] {cert_path.name}: lam={lam}, Target D<={D_target}, "
        f"Worst leaf={worst}, leaves={total_leaves}, branches={total_branches}, "
        f"max_depth={overall_depth}, K={max_k}"
    )
    if endpoint:
        print(f"  [INTERVAL PASS] At lambda={endpoint[0]} every shifted dual bound is <= {endpoint[1]}.")


def main() -> None:
    certs_dir = Path(__file__).resolve().parents[1] / "certificates"
    parser = argparse.ArgumentParser(description="Check rational Farkas trees for the abc LP.")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--all", action="store_true", help="verify every published claim and census")
    group.add_argument("certificate", type=Path, nargs="?", help="verify a single tree")
    args = parser.parse_args()
    if args.all:
        manifest = json.loads((certs_dir / "manifest.json").read_text(encoding="utf-8"))
        names = [entry["file"] for entry in manifest]
        require(len(names) == len(PUBLISHED_FILES) and set(names) == set(PUBLISHED_FILES),
                "Manifest must contain each of the ten published certificates once")
        for entry in manifest:
            name = entry["file"]
            expected = PUBLISHED_FILES[name]
            require((Fraction(entry["lambda"]), Fraction(entry["D_target"])) == expected,
                    f"Manifest claim mismatch for {name}")
            verify_certificate(certs_dir / name, expected, entry)
        print(f"ALL {len(manifest)} CERTIFICATES VERIFIED IN EXACT RATIONAL ARITHMETIC.")
    else:
        path = args.certificate or certs_dir / "cert_lam_1_1_D_11_20.json.gz"
        verify_certificate(path)


if __name__ == "__main__":
    main()
