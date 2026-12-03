/-
  ExceptionalSetHelpers.lean
  Standalone Lean 4.36.0 algebraic and combinatorial helper lemmas for:
    "Certified 11/20 Exceptional-Set Bounds for the abc Conjecture"
  Zero external dependencies (pure Lean 4 core + Init.Omega), zero `sorry`, zero warnings.

  SCOPE CAVEAT (Honest Verification Boundary):
  These theorems formalize elementary algebraic, order-theoretic, and
  arithmetic helper identities used in the paper's cut linearizations and
  D = 1/2 barrier classification. They do NOT formalize the analytic or
  Diophantine proofs (Minkowski, Heath-Brown, Browning-Verzobio, Bombieri-Schmidt,
  Dirichlet characters), nor do they replace the exact rational Farkas tree
  verifier in `verify/verify_abc_certificate.py`.
-/

namespace ExceptionalSetHelpers

/-- 1. Tail-Modulus Non-Negativity & Weight Inequality (Anatomic K-Truncation):
    If `a_sum <= a` and `(K + 1) * a - (K * a_1 + ... + 1 * a_K) <= sig`
    (equivalently `(K + 1) * (a - a_sum) <= sig - weighted_sum`), then the
    tail size `q_sz_tail := sig - weighted_sum` dominates `(K + 1)` times the
    tail cardinality weight `q_w_tail := a - a_sum >= 0`. -/
theorem anatomic_tail_size_dominates (K : Nat) (a a_sum weighted_sum sig : Int)
    (h_sum : a_sum ≤ a)
    (h_wt : ((K : Int) + 1) * a - (((K : Int) + 1) * a_sum - weighted_sum) ≤ sig) :
    0 ≤ a - a_sum ∧ ((K : Int) + 1) * (a - a_sum) ≤ sig - weighted_sum := by
  constructor
  · omega
  · have hmul : ((K : Int) + 1) * (a - a_sum) = ((K : Int) + 1) * a - ((K : Int) + 1) * a_sum :=
      Int.mul_sub ((K : Int) + 1) a a_sum
    omega

/-- 2. Zero-Branching Congruence Dominance for lambda <= 1 (Section 3):
    For `a + b + c <= 1` (scaled by any common denominator `den > 0`),
    if `ak <= a`, `bk <= b`, `c1 <= c`, then the Branch-1 linear bound
    `a + b + c - den` is dominated by the Branch-0 bound
    `a + b + c - ak - bk - c1`, so the 2-branch congruence cut collapses to
    a single linear inequality without branching. -/
theorem zero_branch_cong_dominance (a b c ak bk c1 den : Int)
    (hL : a + b + c ≤ den)
    (ha : ak ≤ a) (hb : bk ≤ b) (hc : c1 ≤ c) :
    a + b + c - den ≤ a + b + c - ak - bk - c1 := by
  omega

/-- 3. Mode LH 2-Term Collapse Dominance (Section 4):
    Since `w_k <= u` and `h_k >= w_k`, the lattice-sum middle term
    `t_2 = q_w + 2*(u - w_k) + h_k` always dominates the diagonal term
    `t_diag = q_w + u`, justifying the 2-term reduction of mode LH. -/
theorem lh_two_term_dominance (q_w u w_k h_k : Int)
    (hw : w_k ≤ u) (hh : w_k ≤ h_k) :
    q_w + u ≤ q_w + 2 * (u - w_k) + h_k := by
  omega

/-- 4. Proposition A9 Guard-Free Minimax Collapse (Section 4):
    When `B ≤ A_lat` the cleared comparison with `B` holds for any integer
    `den_b`. For positive `den_b` this gives the comparison of the paper's
    weighted average with `B` in the zero-threshold case. -/
theorem prop_a9_minimax_collapse (A_lat B num_b den_b : Int)
    (hnum : 0 < num_b) (hAB : B ≤ A_lat) :
    (num_b + den_b) * B ≤ num_b * A_lat + den_b * B := by
  have h1 : num_b * B ≤ num_b * A_lat := Int.mul_le_mul_of_nonneg_left hAB (by omega)
  have h2 : (num_b + den_b) * B = num_b * B + den_b * B := Int.add_mul num_b den_b B
  omega

/-- 5. Proposition A10 Guarded Split Exhaustiveness (Mode MG, Section 5):
    For any `u, q_m : Int`, if the `"le"` guard `q_m <= u` fails then `min(u, q_m) = u`;
    if the `"ge"` guard `u <= q_m` fails then `min(u, q_m) = q_m`; and unconditionally
    `-min(u, q_m) = max(-u, -q_m)`. -/
theorem prop_a10_guard_exhaustiveness (u q_m : Int) :
    (¬ (q_m ≤ u) → min u q_m = u) ∧
    (¬ (u ≤ q_m) → min u q_m = q_m) ∧
    (-(min u q_m) = max (-u) (-q_m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    omega
  · intro h
    omega
  · omega

/-- 6. Unique Symmetric D = 1/2 Power-Vertex Classification (Section 7):
    For integers `k`, the symmetric Egyptian-fraction equation
    `3 / (k + 1) = 1 / 2` (cleared as `2 * 3 = k + 1`) has the unique
    solution `k = 5`, corresponding to `x_1 x_5^5 + y_1 y_5^5 = z_1 z_5^5`. -/
theorem unique_symmetric_half_barrier (k : Nat) :
    (2 * 3 = k + 1) ↔ k = 5 := by
  omega

/-- 7. Exact Enumeration Bound for Asymmetric D = 1/2 Power Triples (Section 7):
    Any integer triple `2 <= ka <= kb <= kc` solving
    `1/(ka+1) + 1/(kb+1) + 1/(kc+1) = 1/2` (cleared as
    `2*((ka+1)*(kb+1) + (ka+1)*(kc+1) + (kb+1)*(kc+1)) = (ka+1)*(kb+1)*(kc+1)`)
    must satisfy `ka <= 5`. The classification below also bounds the middle exponent. -/
theorem half_barrier_min_power_le_five (ka kb kc : Nat)
    (h2 : ka ≤ kb) (h3 : kb ≤ kc)
    (heq : 2 * ((ka + 1) * (kb + 1) + (ka + 1) * (kc + 1) + (kb + 1) * (kc + 1)) =
           (ka + 1) * (kb + 1) * (kc + 1)) :
    ka ≤ 5 := by
  by_cases hle : ka ≤ 5
  · exact hle
  · exfalso
    have ha : 7 ≤ ka + 1 := by omega
    have hb : ka + 1 ≤ kb + 1 := by omega
    have hc : kb + 1 ≤ kc + 1 := by omega
    have h_ab : (ka + 1) * (kb + 1) ≤ (kb + 1) * (kc + 1) := by
      have t1 : (ka + 1) * (kb + 1) ≤ (kb + 1) * (kb + 1) := Nat.mul_le_mul_right (kb + 1) hb
      have t2 : (kb + 1) * (kb + 1) ≤ (kb + 1) * (kc + 1) := Nat.mul_le_mul_left (kb + 1) hc
      exact Nat.le_trans t1 t2
    have h_ac : (ka + 1) * (kc + 1) ≤ (kb + 1) * (kc + 1) := Nat.mul_le_mul_right (kc + 1) hb
    have h_lhs : 2 * ((ka + 1) * (kb + 1) + (ka + 1) * (kc + 1) + (kb + 1) * (kc + 1)) ≤
                 6 * ((kb + 1) * (kc + 1)) := by
      omega
    have h_pos : 0 < (kb + 1) * (kc + 1) := Nat.mul_pos (by omega) (by omega)
    have h_rhs : 7 * ((kb + 1) * (kc + 1)) ≤ (ka + 1) * ((kb + 1) * (kc + 1)) :=
      Nat.mul_le_mul_right ((kb + 1) * (kc + 1)) ha
    have h_assoc : (ka + 1) * (kb + 1) * (kc + 1) = (ka + 1) * ((kb + 1) * (kc + 1)) :=
      Nat.mul_assoc (ka + 1) (kb + 1) (kc + 1)
    omega

/-- The cleared Egyptian-fraction equation classifies all ordered power triples.
    If the middle denominator exceeds 12, its product with the largest
    denominator is at least 13 times the largest. After fixing the first
    denominator this contradicts the equation. The remaining cases are linear. -/
theorem half_barrier_classification (ka kb kc : Nat)
    (ha : 2 ≤ ka) (hab : ka ≤ kb) (hbc : kb ≤ kc) :
    (2 * ((ka + 1) * (kb + 1) + (ka + 1) * (kc + 1) + (kb + 1) * (kc + 1)) =
      (ka + 1) * (kb + 1) * (kc + 1)) ↔
    (ka, kb, kc) ∈ [(2,6,41), (2,7,23), (2,8,17), (2,9,14), (2,11,11),
                     (3,4,19), (3,5,11), (3,7,7), (4,4,9), (5,5,5)] := by
  constructor
  · intro heq
    have hka := half_barrier_min_power_le_five ka kb kc hab hbc heq
    have hkb : kb ≤ 11 := by
      by_cases h : kb ≤ 11
      · exact h
      exfalso
      have hprod := Nat.mul_le_mul_right (kc + 1) (show 13 ≤ kb + 1 by omega)
      have casesA : ka = 2 ∨ ka = 3 ∨ ka = 4 ∨ ka = 5 := by omega
      rcases casesA with h | h | h | h <;> subst ka <;>
        simp only [Nat.mul_assoc] at heq <;> omega
    have casesA : ka = 2 ∨ ka = 3 ∨ ka = 4 ∨ ka = 5 := by omega
    have casesB : kb = 2 ∨ kb = 3 ∨ kb = 4 ∨ kb = 5 ∨ kb = 6 ∨ kb = 7 ∨
                  kb = 8 ∨ kb = 9 ∨ kb = 10 ∨ kb = 11 := by omega
    rcases casesA with h | h | h | h <;> subst ka <;>
      rcases casesB with h | h | h | h | h | h | h | h | h | h <;> subst kb <;>
      simp_all <;> omega
  · intro h
    simp at h
    rcases h with h | h | h | h | h | h | h | h | h | h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;> decide

/-- Weighted addition of the four congruence cuts in the elementary bound.
    The weights cleared by six are (3,1,1,1). The q's are the three sums
    of coordinates removed by the quadratic cuts, and den represents 1. -/
theorem four_congruence_bound (D L den alpha s1 s2 qa qb qc : Int)
    (hweight : 3*L - 2*s1 - s2 ≤ 2*den + alpha)
    (hsum : qa + qb + qc = s1 + 2*s2)
    (hlin : D ≤ max (L-s1) (L-den))
    (ha : D ≤ max (L-qa) (L-den))
    (hb : D ≤ max (L-qb) (L-den))
    (hc : D ≤ max (L-qc) (L-den)) :
    3*D ≤ max (3*(L-den)) (2*den+alpha) := by
  by_cases h : D ≤ L-den <;> omega

end ExceptionalSetHelpers
