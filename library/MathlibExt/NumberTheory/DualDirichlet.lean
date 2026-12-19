/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet approximation for one linear form in several variables

## References

* D. Kleinbock and B. Weiss, [*Friendly measures, homogeneous flows and Dirichlet's theorem*](https://people.brandeis.edu/~kleinboc/Pub/dirichlet1.pdf#page=1),
  §1, equation (1.1), p. 1.
-/

/-- **Dirichlet's bound for a linear form.** Let $\alpha_1,\ldots,\alpha_d$ be real numbers,
$d\ge1$, and let $Q\ge1$ be an integer. There are integers $b_i$, not all zero, with
$|b_i|\le Q$, and an integer $p$ with $|\sum_i b_i\alpha_i-p|<1/Q^d$. The source takes $Q>1$;
the case $Q=1$ is included here.

Source: D. Kleinbock and B. Weiss, [*Friendly measures, homogeneous flows and Dirichlet's theorem*](https://people.brandeis.edu/~kleinboc/Pub/dirichlet1.pdf#page=1),
§1, equation (1.1), p. 1, for one linear form and $T=Q^d$. -/
public theorem Real.exists_int_vector_abs_linearForm_sub_lt {d Q : ℕ} (hd : 0 < d) (hQ : 1 < Q)
    (α : Fin d → ℝ) : ∃ b : Fin d → ℤ, b ≠ 0 ∧ (∀ i, |b i| ≤ (Q : ℤ)) ∧
      ∃ p : ℤ, |(∑ i, b i * α i) - p| < 1 / (Q : ℝ) ^ d := by
  let N := Q ^ d
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  let L (v : Fin d → Fin (Q + 1)) : ℝ := ∑ i, (v i : ℕ) * α i
  let f (v : Fin d → Fin (Q + 1)) : Fin N :=
    ⟨⌊Int.fract (L v) * N⌋₊, (Nat.floor_lt (by positivity)).mpr
      (mul_lt_of_lt_one_left hN (Int.fract_lt_one _))⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin d → Fin (Q + 1)) := by
    simpa [N] using Nat.pow_lt_pow_left (Nat.lt_succ_self Q) hd.ne'
  obtain ⟨v, w, hvw, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let b (i : Fin d) : ℤ := (v i : ℕ) - (w i : ℕ)
  refine ⟨b, fun hb ↦ hvw (funext fun i ↦ Fin.ext ?_), fun i ↦ ?_, ⌊L v⌋ - ⌊L w⌋, ?_⟩
  · have hi := congrFun hb i
    change ((v i : ℕ) : ℤ) - (w i : ℕ) = 0 at hi
    omega
  · dsimp [b]; apply abs_le.mpr; have := (v i).isLt; have := (w i).isLt; omega
  · have hbins := congrArg Fin.val hf
    change ⌊Int.fract (L v) * N⌋₊ = ⌊Int.fract (L w) * N⌋₊ at hbins
    have he : ⌊Int.fract (L v) * N⌋ = ⌊Int.fract (L w) * N⌋ := by
      rw [← Int.natCast_floor_eq_floor (mul_nonneg (Int.fract_nonneg _) hN.le), hbins,
        Int.natCast_floor_eq_floor (mul_nonneg (Int.fract_nonneg _) hN.le)]
    have h := Int.abs_sub_lt_one_of_floor_eq_floor he
    have heq : (∑ i, (b i : ℝ) * α i) = L v - L w := by
      simp [L, b, sub_mul, Finset.sum_sub_distrib]
    rw [heq, Int.cast_sub, show (Q : ℝ) ^ d = N by simp [N], lt_div_iff₀ hN, ← abs_of_pos hN,
      ← abs_mul]
    convert h using 2
    simp only [Int.fract]
    ring
