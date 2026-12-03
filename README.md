# Certified $11/20$ Exceptional-Set Bounds for the $abc$ Conjecture via Congruence Energy, Multiplicative Character Factorization, and Exact Rational Farkas Trees

**Status:** Public preprint for independent mathematical and computational review. The exact rational LP Farkas proof trees are verified with zero floating-point tolerance; the analytic and Diophantine cut proofs remain unverified by independent human referees.  
**Project director and corresponding author:** Akram Younso · [AkramYounso@protonmail.com](mailto:AkramYounso@protonmail.com)

[Immutable release v1.0.0](https://github.com/Aky-lab/abc-exceptional-set-11-20/releases/tag/v1.0.0) · [ABC Papers Hub index (private)](https://github.com/Aky-lab/abc-papers-hub#papers-index)

## Core Claims (Strictly Scoped)
1. **Theorem 1.1 (Certified $11/20$ Exceptional-Set Bound):** Unconditionally, for every $\lambda \in (0, 1]$ and every $\varepsilon > 0$,
   $$N_\lambda(X) \;\ll_\varepsilon\; X^{\frac{11}{20} + \varepsilon} \;=\; X^{0.55 + \varepsilon},$$
   improving Bernert–Browning–Lichtman–Teräväinen (`arXiv:2410.12234`) from $3/5 = 0.600$ (for $\lambda < 1$) and $13/20 = 0.650$ (at $\lambda = 1$) down to $11/20 = 0.550$ uniformly up to $\lambda = 1$. *(Bounds the global counting function $N_\lambda(X)$, not the pointwise $abc$ conjecture.)*
2. **Theorem 1.2 (Certified $10$-Point $\lambda$-Curve on $[9/11, 2]$):** Every grid point in $\{9/11, 5/6, 7/8, 9/10, 19/20, 1, 5/4, 3/2, 7/4, 2\}$ is backed by its own standalone zero-tolerance exact rational Farkas proof tree in `certificates/`, including the sub-square-root bound $N_{7/8}(X) \ll_\varepsilon X^{62/125+\varepsilon} = X^{0.496+\varepsilon}$ and a $15$-leaf elementary congruence-lattice proof (no determinant method) of Kane's sharp exponent $N_2(X) \ll_\varepsilon X^{1+\varepsilon}$.
3. **Theorem 1.3 (Method-Specific $D = 1/2$ Structural Barrier):** Shows that the symmetric fifth-power exponent vector at $D=1/2$ satisfies the base rows and every cut disjunction, gives the corresponding full-circle norm and uniform fiber-summation costs, and classifies all $10$ integer triples solving $\frac{1}{k_a+1}+\frac{1}{k_b+1}+\frac{1}{k_c+1} = \frac{1}{2}$ (with $(5,5,5)$ unique symmetric).

The same dual vectors give $N_\lambda(X)=o(X^{1/2})$ for every fixed $0<\lambda<1229/1398$ and $N_\lambda(X)\ll_\varepsilon X^{3/5+\varepsilon}$ for $0<\lambda\le88/85$. The verifier checks the two additional endpoint bounds leaf by leaf. A separate four-cut argument gives $N_\lambda(X)\ll_\varepsilon X^{\max(1,\lambda-1)+\varepsilon}$, recovering Kane's upper-bound exponent throughout $2\le\lambda\le3$.

## Files
- [`paper.pdf`](paper.pdf) — Compiled `amsart` PDF.
- [`paper.tex`](paper.tex) — Full self-contained LaTeX manuscript.
- [`certificates/`](certificates/) — All $10$ gzipped exact rational Farkas proof trees (`cert_lam_*.json.gz`) plus [`manifest.json`](certificates/manifest.json).
- [`verify/verify_abc_certificate.py`](verify/verify_abc_certificate.py) — Zero-tolerance pure-stdlib exact `fractions.Fraction` verifier for all $10$ certificates (zero external dependencies, zero floating-point arithmetic).
- [`verify/verify_cut_lemmas.py`](verify/verify_cut_lemmas.py) — Pure-stdlib helper test suite checking finite-range instances of the elementary cut ingredients and the $D = 1/2$ barrier classification.
- [`lean/ExceptionalSetHelpers.lean`](lean/ExceptionalSetHelpers.lean) — $9$ standalone Lean 4.36.0 algebraic/order/combinatorial helper lemmas, including an iff classification of all ten sorted power triples (`0` warnings, `0` errors, `0` `sorry`). *Explicitly scoped as elementary helpers only; does not formalize the analytic or Diophantine theorems.*

## Verify Locally
```bash
python verify/verify_abc_certificate.py          # Main 11/20 certificate (94,910 leaves)
python verify/verify_abc_certificate.py --all    # All 10 lambda-curve certificates
python verify/test_certificate.py              # Formula, barrier, and rejection regressions
python verify/verify_cut_lemmas.py               # 7 elementary helper suites
lean +leanprover/lean4:v4.36.0 lean/ExceptionalSetHelpers.lean  # 9 helper theorems
```

## An invitation to AI research laboratories

I invite researchers interested in AI-assisted mathematical discovery to examine how the paper obtains the exponent $11/20$. Section 6 shows how inequalities for counting exceptional $abc$ triples fit together. You can follow the same argument computationally by running the [Python verifier](verify/verify_abc_certificate.py) on the main certificate. It checks the rational inequality at each of its 94,910 leaves.

I am seeking frontier-model access and compute credits to continue this independent programme. One concrete project would be to extend the [Lean development](lean/ExceptionalSetHelpers.lean) with a proof that a verified certificate bounds the exponent whenever its analytic inequalities hold, and then use Lean to check the $11/20$ certificate itself.

Akram Younso · [Project contact](mailto:AkramYounso@protonmail.com)
