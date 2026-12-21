/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# A reverse triangle inequality for positive-operator-valued seminorms

Let `F` send a complex vector space `X` to positive operators on a complex inner product space, with
`F (x + y) ≤ F x + F y` and `F (a • x) = ‖a‖ • F x` (an operator-valued seminorm). Then
`‖F x - F y‖ ≤ ‖F (x - y)‖`.

The operator inequalities give `-F (x - y) ≤ F x - F y ≤ F (x - y)` in the Loewner order, and the
norm of a self-adjoint operator is the supremum of the absolute values of its unit-vector
Rayleigh quotients.

## Main results

* `ContinuousLinearMap.norm_sub_le_of_isPositive_of_le_add`: the inequality.
-/

@[expose] public section

namespace ContinuousLinearMap

/-- If `F : X → (H →L[ℂ] H)` takes positive values, is subadditive in the Loewner order and
absolutely homogeneous (`F (a • x) = ‖a‖ • F x`), then `‖F x - F y‖ ≤ ‖F (x - y)‖`. -/
theorem norm_sub_le_of_isPositive_of_le_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {X : Type*} [AddCommGroup X] [Module ℂ X]
    (F : X → H →L[ℂ] H) (h_pos : ∀ x : X, (F x).IsPositive)
    (h_triangle : ∀ x y : X, F (x + y) ≤ F x + F y)
    (h_smul : ∀ (a : ℂ) (x : X), F (a • x) = ‖a‖ • F x) (x y : X) :
    ‖F x - F y‖ ≤ ‖F (x - y)‖ := by
  have hFxy := h_pos (x - y)
  have hFxy_symm : (↑(F (x - y)) : H →ₗ[ℂ] H).IsSymmetric := hFxy.1
  have hFx_symm : (↑(F x) : H →ₗ[ℂ] H).IsSymmetric := (h_pos x).1
  have hFy_symm : (↑(F y) : H →ₗ[ℂ] H).IsSymmetric := (h_pos y).1
  have hT_symm : (↑(F x - F y) : H →ₗ[ℂ] H).IsSymmetric := hFx_symm.sub hFy_symm
  have h_upper : F x ≤ F (x - y) + F y := by
    have h := h_triangle (x - y) y
    rwa [sub_add_cancel] at h
  have h_neg : F (y - x) = F (x - y) := by
    have heq : y - x = (-1 : ℂ) • (x - y) := by module
    rw [heq, h_smul]
    simp [norm_neg]
  have h_lower : F y ≤ F (x - y) + F x := by
    have h := h_triangle (y - x) x
    rw [sub_add_cancel] at h
    rwa [h_neg] at h
  have h_upper_re : ∀ w, (F x - F y).reApplyInnerSelf w ≤ (F (x - y)).reApplyInnerSelf w := by
    intro w
    have h1 : 0 ≤ (F (x - y) + F y - F x).reApplyInnerSelf w := h_upper.2 w
    simp only [reApplyInnerSelf_apply, sub_apply, add_apply, map_sub, map_add,
      inner_sub_left, inner_add_left] at h1 ⊢
    linarith
  have h_lower_re : ∀ w, -(F (x - y)).reApplyInnerSelf w ≤ (F x - F y).reApplyInnerSelf w := by
    intro w
    have h1 : 0 ≤ (F (x - y) + F x - F y).reApplyInnerSelf w := h_lower.2 w
    simp only [reApplyInnerSelf_apply, sub_apply, add_apply, map_sub, map_add,
      inner_sub_left, inner_add_left] at h1 ⊢
    linarith
  rw [norm_eq_iSup_rayleighQuotient _ hT_symm,
      norm_eq_iSup_rayleighQuotient _ hFxy_symm]
  apply ciSup_le
  intro v
  apply le_ciSup_of_le (bddAbove_rayleighQuotient _) v
  have hFxy_nonneg : 0 ≤ (F (x - y)).rayleighQuotient v := by
    unfold rayleighQuotient
    exact div_nonneg (hFxy.2 v) (by positivity)
  rw [abs_of_nonneg hFxy_nonneg]
  rw [abs_le]
  constructor
  · unfold rayleighQuotient
    rw [show -((F (x - y)).reApplyInnerSelf v / ‖v‖ ^ 2) =
        (-(F (x - y)).reApplyInnerSelf v) / ‖v‖ ^ 2 from (neg_div _ _).symm]
    apply div_le_div_of_nonneg_right (h_lower_re v) (by positivity)
  · unfold rayleighQuotient
    apply div_le_div_of_nonneg_right (h_upper_re v) (by positivity)

end ContinuousLinearMap
