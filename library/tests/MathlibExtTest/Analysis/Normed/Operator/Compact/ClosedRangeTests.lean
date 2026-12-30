/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.Operator.Compact.ClosedRange
import MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator

/-! # Closed range tests for compact operators -/

open MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator
open scoped lp InnerProductSpace

-- A projection between different Banach spaces with a nontrivial kernel.
example : IsClosed (Set.range (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  have hc := isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℝ ℝ ℝ)
  exact hc.isClosed_range_iff_finiteDimensional.mpr inferInstance

example : FiniteDimensional ℂ (0 : ℂ →L[ℂ] ℂ).range := by
  have hc : IsCompactOperator (0 : ℂ →L[ℂ] ℂ) := isCompactOperator_zero
  apply hc.isClosed_range_iff_finiteDimensional.mp
  simp

-- Division of the nth coordinate by n + 1 is compact and injective on ℓ².
private theorem coeff_bound : ∃ C, ∀ n : ℕ, ‖(n + 1 : ℝ)⁻¹‖ ≤ C := by
  refine ⟨1, fun n ↦ ?_⟩
  rw [norm_inv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

private noncomputable def decay := diagonalCLM (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) coeff_bound

example : ¬ IsClosed (Set.range decay) ∧
    (¬ ∃ K, AntilipschitzWith K (decay.comp decay.kerᗮ.subtypeL)) ∧
    ¬ decay.IsInvertible := by
  have hc : IsCompactOperator decay := by
    rw [decay, isCompactOperator_diagonalCLM_iff, Nat.cofinite_eq_atTop]
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  apply hc.illPosed_of_infiniteDimensional_range
  intro hfin
  have hi : Function.Injective decay := by
    intro x y h
    ext n
    have he := congrArg (fun z : ℓ²(ℕ, ℝ) ↦ z n) h
    simp only [decay, diagonalCLM_apply] at he
    exact mul_left_cancel₀ (by positivity) he
  have : FiniteDimensional ℝ ℓ²(ℕ, ℝ) :=
    FiniteDimensional.of_injective decay.toLinearMap.rangeRestrict
      (decay.toLinearMap.injective_rangeRestrict_iff.mpr hi)
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have : Finite ℕ := b.orthonormal.linearIndependent.finite
  exact not_finite ℕ
