/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The key estimate for a forward-backward-forward step

Let `x⋆ ∈ C` solve the variational inequality `⟪F x⋆, z - x⋆⟫ ≥ 0` on `C` for a pseudomonotone,
`L`-Lipschitz `F`, with step size `λ > 0`. If `y ∈ C` satisfies the projection inequality for `y = P_C (x - λ F x)` and
`x⁺ = y + λ (F x - F y)` (Tseng's forward-backward-forward step), then
`‖x⁺ - x⋆‖² ≤ ‖x - x⋆‖² - (1 - λ² L²) ‖y - x‖²`.

## Main declarations

* `norm_sub_sq_le_of_forwardBackwardForward_step`
-/

@[expose] public section

open InnerProductSpace

/-- Tseng's forward-backward-forward estimate: for a pseudomonotone `L`-Lipschitz `F`, step size
`λ > 0`, a solution `x⋆` of the variational inequality on `C`, `y` the projection of `x - λ F x`
onto `C` (given by its variational characterization) and `x⁺ = y + λ (F x - F y)`,
`‖x⁺ - x⋆‖² ≤ ‖x - x⋆‖² - (1 - λ² L²) ‖y - x‖²`. -/
theorem norm_sub_sq_le_of_forwardBackwardForward_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (F : E → E) (x y x_star x_next : E) (lam L : ℝ)
    (hlam : 0 < lam)
    (hxstarC : x_star ∈ C) (hyC : y ∈ C)
    (hxstar_sol : ∀ z ∈ C, ⟪F x_star, z - x_star⟫_ℝ ≥ 0)
    (h_pseudo : ∀ u ∈ C, ∀ v ∈ C,
      ⟪F u, v - u⟫_ℝ ≥ 0 → ⟪F v, v - u⟫_ℝ ≥ 0)
    (h_proj : ∀ z ∈ C, ⟪z - y, y - x + lam • F x⟫_ℝ ≥ 0)
    (h_lip : ∀ u v : E, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hx_next : x_next = y + lam • (F x - F y)) :
    ‖x_next - x_star‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 - (1 - lam ^ 2 * L ^ 2) * ‖y - x‖ ^ 2 := by
  have h_pseudo_ineq : ⟪F y, y - x_star⟫_ℝ ≥ 0 := by
    apply h_pseudo x_star hxstarC y hyC
    exact hxstar_sol y hyC
  have h_proj_ineq : ⟪x_star - y, y - x + lam • F x⟫_ℝ ≥ 0 :=
    h_proj x_star hxstarC
  have h_lip_ineq : ‖F x - F y‖ ≤ L * ‖x - y‖ := h_lip x y
  have h1 : ⟪x_star - y, x_next - x⟫_ℝ ≥ 0 := by
    have heq : x_next - x = (y - x) + lam • (F x - F y) := by
      rw [hx_next]; abel
    rw [heq, inner_add_right, inner_smul_right]
    have hproj' : ⟪x_star - y, y - x⟫_ℝ + lam * ⟪x_star - y, F x⟫_ℝ ≥ 0 := by
      have : ⟪x_star - y, y - x + lam • F x⟫_ℝ = ⟪x_star - y, y - x⟫_ℝ + lam * ⟪x_star - y, F x⟫_ℝ := by
        rw [inner_add_right, inner_smul_right]
      linarith
    have hFy_neg : ⟪x_star - y, F y⟫_ℝ ≤ 0 := by
      have h1 : ⟪x_star - y, F y⟫_ℝ = -⟪F y, y - x_star⟫_ℝ := by
        have : ⟪x_star - y, F y⟫_ℝ = ⟪F y, x_star - y⟫_ℝ := by
          rw [real_inner_comm]
        rw [this]
        have : ⟪F y, x_star - y⟫_ℝ = -⟪F y, y - x_star⟫_ℝ := by
          rw [← inner_neg_right]; congr 1; abel
        exact this
      linarith
    have hsub : ⟪x_star - y, F x - F y⟫_ℝ = ⟪x_star - y, F x⟫_ℝ - ⟪x_star - y, F y⟫_ℝ := by
      rw [inner_sub_right]
    nlinarith
  have hx'_eq : x_next - x = (y - x) + lam • (F x - F y) := by rw [hx_next]; abel
  have h_expand : ‖x_next - x_star‖ ^ 2 = ‖x - x_star‖ ^ 2 + 2 * ⟪x - x_star, x_next - x⟫_ℝ + ‖x_next - x‖ ^ 2 := by
    have : x_next - x_star = (x - x_star) + (x_next - x) := by abel
    rw [this, norm_add_sq_real]
  have h_split : ⟪x - x_star, x_next - x⟫_ℝ = ⟪x - y, x_next - x⟫_ℝ + ⟪y - x_star, x_next - x⟫_ℝ := by
    have : x - x_star = (x - y) + (y - x_star) := by abel
    rw [this, inner_add_left]
  have h_neg : ⟪y - x_star, x_next - x⟫_ℝ ≤ 0 := by
    have : ⟪y - x_star, x_next - x⟫_ℝ = -⟪x_star - y, x_next - x⟫_ℝ := by
      rw [← inner_neg_left]; congr 1; abel
    linarith
  have h_inner_xy : ⟪x - y, x_next - x⟫_ℝ = -‖y - x‖ ^ 2 + lam * ⟪x - y, F x - F y⟫_ℝ := by
    rw [hx'_eq, inner_add_right, inner_smul_right]
    congr 1
    have : ⟪x - y, y - x⟫_ℝ = -⟪x - y, x - y⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    rw [this, real_inner_self_eq_norm_sq]
    have : ‖x - y‖ = ‖y - x‖ := norm_sub_rev _ _
    rw [this]
  have h_norm_x'x : ‖x_next - x‖ ^ 2 = ‖y - x‖ ^ 2 + 2 * lam * ⟪y - x, F x - F y⟫_ℝ + lam ^ 2 * ‖F x - F y‖ ^ 2 := by
    rw [hx'_eq]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs]
    have : |lam| = lam := abs_of_pos hlam
    rw [this]; ring
  have h_comm : ⟪x - y, F x - F y⟫_ℝ = -⟪y - x, F x - F y⟫_ℝ := by
    rw [← inner_neg_left]; congr 1; abel
  have h_lip_sq : ‖F x - F y‖ ^ 2 ≤ L ^ 2 * ‖y - x‖ ^ 2 := by
    have h2 : ‖x - y‖ = ‖y - x‖ := norm_sub_rev _ _
    have h1' : ‖F x - F y‖ ≤ L * ‖y - x‖ := by rw [← h2]; exact h_lip_ineq
    calc ‖F x - F y‖ ^ 2 ≤ (L * ‖y - x‖) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _) h1'
        _ = L ^ 2 * ‖y - x‖ ^ 2 := by ring
  nlinarith [h_expand, h_split, h_neg, h_inner_xy, h_norm_x'x, h_comm, h_lip_sq,
             sq_nonneg ‖y - x‖, sq_nonneg ‖F x - F y‖, sq_nonneg lam]
