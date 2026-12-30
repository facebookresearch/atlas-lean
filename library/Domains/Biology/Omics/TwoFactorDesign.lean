/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.IdenticalConditionBatch
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-factor additive designs

The columns are ordered as intercept, condition and batch. Identifiability here concerns
only the fitted means, not causal effects or precision.
-/

namespace Domains.Biology.Omics.TwoFactorDesign

variable {n : ℕ} (X : Matrix (Fin n) (Fin 3) ℝ)

private theorem rank_nullity : X.rank + Module.finrank ℝ X.mulVecLin.ker = 3 := by
  simpa [Matrix.rank, Module.finrank_pi] using X.mulVecLin.finrank_range_add_finrank_ker

private theorem intercept_eq_zero {i : Fin n} (hi : X i = ![1, 0, 0]) {v : Fin 3 → ℝ}
    (hv : X.mulVec v = 0) : v 0 = 0 := by
  simpa [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hi] using congrFun hv i

private theorem diagonal (heq : ∀ i, X i 1 = X i 2) (i j : Fin n)
    (hi : X i = ![1, 0, 0]) (hj : X j = ![1, 1, 1]) :
    X.mulVecLin.ker = Submodule.span ℝ {![0, 1, -1]} ∧ X.rank = 2 ∧
      X.mulVec ![2, 3, 0] = X.mulVec ![2, 1, 2] ∧
      X.mulVec ![2, 3, 0] i = 2 ∧ X.mulVec ![2, 3, 0] j = 5 := by
  have hker : X.mulVecLin.ker = Submodule.span ℝ {![0, 1, -1]} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have hv₀ := intercept_eq_zero X hi hv
      have hv₁ : v 1 + v 2 = 0 := by
        simpa [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hj, hv₀] using congrFun hv j
      refine ⟨v 1, ?_⟩
      funext r
      fin_cases r <;> simp [hv₀, neg_eq_of_add_eq_zero_right hv₁]
    · rintro ⟨t, rfl⟩
      funext r
      simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, heq r]
  refine ⟨hker, ?_, ?_, ?_, ?_⟩
  · have hn : ![0, 1, -1] ≠ (0 : Fin 3 → ℝ) := fun h => by simpa using congrFun h 1
    have hr := rank_nullity X
    rw [hker, finrank_span_singleton hn] at hr
    omega
  · funext r
    simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, heq r]
    ring
  · norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hi]
  · norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hj]

private theorem singleLevel (hn : 0 < n) (h : ∀ i, X i = ![1, 1, 1]) :
    (∀ v, v ∈ X.mulVecLin.ker ↔ v 0 + v 1 + v 2 = 0) ∧
      Module.finrank ℝ X.mulVecLin.ker = 2 ∧ X.rank = 1 := by
  have hrank : X.rank = 1 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hr : X.row = fun _ => ![1, 1, 1] := funext h
    rw [Matrix.rank_eq_finrank_span_row, hr, Set.range_const]
    exact finrank_span_singleton fun he => by simpa using congrFun he 0
  refine ⟨?_, ?_, hrank⟩
  · intro v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      simpa [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, h] using congrFun hv ⟨0, hn⟩
    · intro hv
      funext i
      simpa [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, h] using hv
  · have := rank_nullity X
    omega

private theorem crossed (i j k : Fin n) (hi : X i = ![1, 0, 0]) (hj : X j = ![1, 1, 0])
    (hk : X k = ![1, 0, 1]) :
    (X.submatrix ![i, j, k] id).det = 1 ∧ X.mulVecLin.ker = ⊥ ∧ X.rank = 3 ∧
      ∀ l, X l = ![1, 1, 1] → ∀ v, X.mulVec v i + X.mulVec v l = X.mulVec v j + X.mulVec v k := by
  have hker : X.mulVecLin.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    rw [Matrix.mulVecLin_apply] at hv
    have hv₀ := intercept_eq_zero X hi hv
    have hv₁ : v 1 = 0 := by
      simpa [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hj, hv₀] using congrFun hv j
    have hv₂ : v 2 = 0 := by
      simpa [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hk, hv₀] using congrFun hv k
    funext r
    fin_cases r <;> assumption
  refine ⟨?_, hker, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp [hi, hj, hk]
  · have hr := rank_nullity X
    rw [Submodule.finrank_eq_zero.mpr hker, add_zero] at hr
    exact hr
  · intro l hl v
    simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hi, hj, hk, hl]
    ring

/-- Two coefficient triples for a finite real design give equal fitted means exactly when
these triples differ by a kernel vector. If the condition and batch columns coincide (even
with no samples), rank is below three and any nonzero transfer between slopes changes both
without changing the means. In an additive binary design:

* With identical condition and batch columns and rows `100` and `111`, the kernel is
  the line `(0,t,-t)` and rank is two. Both `(2,3,0)` and `(2,1,2)` give the same fitted
  means, with values 2 and 5 on these rows, respectively.
* A nonempty design consisting solely of `111` has rank one and kernel the plane of
  triples summing to zero.
* Rows `100`, `110`, `101` in this order give a determinant-one minor, zero kernel and
  rank three, with or without `111`. If present, its mean plus that at `100` equals the
  sum of the means at `110` and `101`.

The row conditions suffice even if other rows are not binary.

Sources: Love, Anders and Huber, DESeq2 1.46.0, “Model matrix not full rank,” subsection
“Linear combinations”, give the identical batch and condition columns and state that their
separate effects cannot be fit. For the exercise, Holmes and Huber, §8.7.1, equation 8.1,
give the two-factor mean (omit the interaction for an additive model). Use rank–nullity,
Axler, *Linear Algebra Done Right*, 4th ed., §3B, Definition 3.11 and Theorem 3.21, after
computing the kernel. -/
public theorem two_factor_design :
    (∀ u v, X.mulVec u = X.mulVec v ↔ u - v ∈ X.mulVecLin.ker) ∧
    ((∀ i, X i 1 = X i 2) → X.rank < 3 ∧
      (∀ (v : Fin 3 → ℝ) (t : ℝ), t ≠ 0 → X.mulVec ![v 0, v 1 + t, v 2 - t] = X.mulVec v ∧
        v 1 + t ≠ v 1 ∧ v 2 - t ≠ v 2) ∧
      ∀ i j, X i = ![1, 0, 0] → X j = ![1, 1, 1] →
        X.mulVecLin.ker = Submodule.span ℝ {![0, 1, -1]} ∧ X.rank = 2 ∧
        X.mulVec ![2, 3, 0] = X.mulVec ![2, 1, 2] ∧
        X.mulVec ![2, 3, 0] i = 2 ∧ X.mulVec ![2, 3, 0] j = 5) ∧
    (0 < n → (∀ i, X i = ![1, 1, 1]) →
      (∀ v, v ∈ X.mulVecLin.ker ↔ v 0 + v 1 + v 2 = 0) ∧
        Module.finrank ℝ X.mulVecLin.ker = 2 ∧ X.rank = 1) ∧
    (∀ i j k, X i = ![1, 0, 0] → X j = ![1, 1, 0] → X k = ![1, 0, 1] →
      (X.submatrix ![i, j, k] id).det = 1 ∧ X.mulVecLin.ker = ⊥ ∧ X.rank = 3 ∧
      ∀ l, X l = ![1, 1, 1] → ∀ v, X.mulVec v i + X.mulVec v l = X.mulVec v j + X.mulVec v k) := by
  refine ⟨?_, ?_, singleLevel X, crossed X⟩
  · intro u v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero]
  · intro heq
    obtain ⟨hrank, htransfer⟩ :=
      WantedExt.Biology.IdenticalConditionBatchWanted.rank_lt_three_and_nonidentifiable n X heq
    exact ⟨hrank, htransfer, diagonal X heq⟩

end Domains.Biology.Omics.TwoFactorDesign
