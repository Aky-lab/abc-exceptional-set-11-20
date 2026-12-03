"""Regression tests for the paper's certificate reader and inequality translation."""
import gzip
import json
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path

import verify_abc_certificate as verifier

ROOT = Path(__file__).resolve().parents[1]
CERTS = ROOT / "certificates"
K = 10
# Table 1, independent of the verifier's square-root rounding implementation.
PAPER_RHO = {
    2: F(442,625), 3: F(577351,10**6), 4: F(1,2), 5: F(473607,10**6),
    6: F(908249,2*10**6), 7: F(175593,400000), 8: F(426777,10**6),
    9: F(416667,10**6), 10: F(204057,500000),
}


def distinct_cuts():
    seen = set()
    for path in sorted(CERTS.glob("*.json.gz")):
        trees = [r["tree"] for r in verifier.load_cert_json(path)["regions"]]
        while trees:
            node = trees.pop()
            if node["type"] == "leaf":
                continue
            cut = node["cut"]
            key = json.dumps(cut)
            if key not in seen:
                seen.add(key)
                yield cut
            if node["type"] == "branch":
                trees.extend((node["left"], node["right"]))
            else:
                trees.extend(node["children"])


def paper_branches(cut, x):
    """Evaluate the displayed bounds directly at x, without constructing LP rows."""
    weights = [[0] + x[t*K:(t+1)*K] for t in range(3)]
    totals = x[30:33]
    cores = x[33:36]
    alpha = x[37]
    L = sum(totals)
    guards = []
    family = cut[0]
    if family in ("gon", "cong", "a4"):
        k, t, sets = cut[1], cut[-2], cut[-1]
        outer = L - sum(weights[s][i] for s in range(3) for i in sets[s])
        delta = sum(F(i, 1 if s == t else k)*weights[s][i]
                    for s in range(3) for i in sets[s]) - 1
        rho = PAPER_RHO[cut[2]] if family == "a4" else 1
        bounds = [outer, outer + rho*delta]
        if family == "a4" and k == 2 and t != 2:
            bounds.append(sum(totals[s] - sum(weights[s][1::2])/2
                              for s in range(3) if s != t))
        return guards, bounds
    t = cut[1]
    r, s = [i for i in range(3) if i != t]
    if family == "a6c":
        return guards, [L/2, totals[t]/2 + totals[r] + totals[s] - cores[cut[2]]]
    indices = cut[2]
    qw = sum(weights[t][i] for i in indices)
    qs = sum(i*weights[t][i] for i in indices)
    if 0 in indices:
        qw += totals[t] - sum(weights[t])
        qs += (alpha if t == 0 else 1) - sum(i*w for i, w in enumerate(weights[t]))

    def side(j, spec):
        mode, *args = spec
        u, w = totals[j], weights[j]
        sigma = alpha if 0 in (t, j) else 1
        diag, nm = qw + u, qw + sigma - qs
        if mode == "A":
            return [diag, 2*u]
        if mode == "B":
            return [diag, (3*u - cores[j] + nm)/2]
        if mode in ("MD", "MG"):
            savings = [0]
            for i, m, *flag in args[0]:
                if flag == ["le"]:
                    guards.append(w[i] - qs/m)
                    options = [w[i]]
                elif flag == ["ge"]:
                    guards.append(qs/m - w[i])
                    options = [qs/m]
                else:
                    options = [qs/m, w[i]]
                savings = [part + new for new in options for part in savings]
            return [qw + 2*u - saving for saving in savings]
        k, block, *rest = args
        wk = sum(w[i] for i in block)
        hk = sum(F(i, k)*w[i] for i in block)
        a = qw + 2*(u-wk)
        lat = a + 2*hk - qs
        if mode == "LH":
            return [a+hk, lat]
        if mode == "LM":
            return [diag, a+(sigma-qs)/k, lat]
        m = max(i//k for i in block)
        jv = rest[0] if rest else 0
        rem = sum(w[i] for i in range(1, K+1) if jv and i % jv == 0 and i not in block)
        if mode == "SA":
            beta, b = 1, 2*u
        elif mode == "SB":
            beta, b = F(3, 2*m) + F(k, 2) - 1, (3*u-rem+nm)/2
        elif mode == "SD1":
            q0 = sum(weights[t][i] for i in indices if i and i % rest[1] == 0)
            beta, b = F(5, 4*m) + F(3*k, 4) - 1, (5*u-rem+3*nm-q0)/4
        else:
            raise ValueError(mode)
        return [diag, lat, (beta*a+b)/(beta+1)]

    bounds = [(b+c)/2 for b, c in product(side(r, cut[3]), side(s, cut[4]))]
    return guards, bounds


class CertificateTests(unittest.TestCase):
    def test_base_and_region_formulas(self):
        self.assertEqual(PAPER_RHO, {m: verifier.RHO_A4[m] for m in range(2, K+1)})
        for lam in (F(7, 8), F(5, 4)):
            rows, rhs, n, idx_d = verifier.build_base_system_exact(K, lam)
            self.assertEqual((n, idx_d), (38, 36))
            for j in [None, *range(n)]:
                x = [F(0)]*n
                if j is not None:
                    x[j] = F(1)
                w = [x[t*K:(t+1)*K] for t in range(3)]
                u, core = x[30:33], x[33:36]
                d, alpha = x[36:]
                L = sum(u)
                expected = [lam-L, u[1]-u[2], 1-alpha]
                for t in range(3):
                    tail = u[t] - sum(w[t])
                    size = sum(i*v for i, v in enumerate(w[t], 1))
                    expected.extend((tail, (alpha if t == 0 else 1)-size-(K+1)*tail))
                expected.extend(L-s-d for s in u)
                for t in range(3):
                    expected.extend(core[t]-sum(w[t][k-1::k]) for k in range(2, K+1))
                expected.append(4*L-sum(core)-6*d)
                for t in range(3):
                    expected.append(3*L-u[t]-sum(core)+core[t]-4*d)
                if lam <= 1:
                    for k in range(K):
                        for t in (2, 1, 0):
                            expected.append(L-d-sum(w[i][0 if i == t else k] for i in range(3)))
                def slacks(rs, bs):
                    return [b-row.get(j, 0) for row, b in zip(rs, bs)]
                self.assertEqual(slacks(rows, rhs), expected)
                for name, order in zip(verifier.CANONICAL_REGIONS, ((0,1,2), (1,0,2), (1,2,0))):
                    region, bounds = verifier.region_rows_exact(name, K)
                    # b>=c is imposed globally. The other adjacent comparisons
                    # are region rows, in the order used by the archived trees.
                    regional = [u[left]-u[right] for left, right in zip(order, order[1:])
                                if (left, right) != (1, 2)]
                    for r, s in ((0,1), (0,2), (1,2)):
                        larger = min((r, s), key=order.index)
                        regional.extend(L+u[larger]-core[t]-2*d for t in (r,s))
                    self.assertEqual(slacks(region, bounds), regional)

    def test_shifted_endpoint_uses_budget_multiplier(self):
        with self.assertRaisesRegex(ValueError, "Shifted leaf bound"):
            verifier.verify_tree_under_base(
                {"type": "leaf", "y": [[0, 1, 1]]}, [{0: F(1)}], [F(11,20)],
                1, 0, K, F(11,20), Counter(), Counter(), Counter(), (F(1,10), F(3,5)),
            )

    def test_archived_cut_formulas(self):
        # At D=0 a bound row has slack / coeff(D) equal to its affine RHS.
        # Origin and coordinate vectors determine every coefficient, including
        # on branches that never maximize the bound at a sample point.
        points = []
        for coordinate in [None] + [j for j in range(38) if j != 36]:
            x = [F(0)]*38
            if coordinate is not None:
                x[coordinate] = F(1)
            points.append((coordinate, x))
        for cut in distinct_cuts():
            rows = (verifier.validate_and_branch(cut, K) if cut[0] in ("gon", "cong")
                    else verifier.validate_and_multi_branch(cut, K))
            for coordinate, x in points:
                guards, bounds = [], []
                for row, rhs in rows:
                    slack = rhs - row.get(coordinate, 0)
                    if 36 in row:
                        self.assertGreater(row[36], 0)
                        bounds.append(slack / row[36])
                    else:
                        guards.append(slack)
                self.assertEqual((guards, bounds), paper_branches(cut, x), cut)

    def test_barrier_witness(self):
        x = [F(0)]*38
        for t in range(3):
            x[t*K] = x[t*K+4] = x[33+t] = F(1, 6)
            x[30+t] = F(1, 3)
        x[36], x[37] = F(1, 2), F(1)
        def holds(row, rhs):
            return sum(c*x[i] for i, c in row.items()) <= rhs
        rows, rhs, _, _ = verifier.build_base_system_exact(K, F(1))
        self.assertTrue(all(holds(row, b) for row, b in zip(rows, rhs)))
        for region in verifier.CANONICAL_REGIONS:
            rows, rhs = verifier.region_rows_exact(region, K)
            self.assertTrue(all(holds(row, b) for row, b in zip(rows, rhs)))
        for cut in distinct_cuts():
            guards, bounds = paper_branches(cut, x)
            self.assertTrue(any(g >= 0 for g in guards) or x[36] <= max(bounds), cut)

    def test_optimized_python_rejects_bad_proofs(self):
        name = "cert_lam_2_1_D_1_1.json.gz"
        def erase_dual(data):
            data["regions"][0]["tree"]["right"]["y"] = []
        def lose_region(data):
            data["regions"].pop()
        def change_claim(data):
            data["D_target"] = [2, 1]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / name
            for mutate in (erase_dual, lose_region, change_claim):
                data = verifier.load_cert_json(CERTS / name)
                mutate(data)
                path.write_bytes(gzip.compress(json.dumps(data).encode()))
                run = subprocess.run([sys.executable, "-O", verifier.__file__, path],
                                     capture_output=True, text=True)
                self.assertNotEqual(run.returncode, 0)
                self.assertIn("ValueError", run.stderr)
                self.assertNotIn("PASS", run.stdout)


if __name__ == "__main__":
    unittest.main()
