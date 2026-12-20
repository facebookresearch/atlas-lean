/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.DivisionSeries

@[expose] public section

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables MvPowerSeries

/-! The series `w₀` in the last variables, embedded in `ℂ × ℂ`, has weighted norm `R₁`. -/

example (R : Fin 2 → ℝ) :
    l1Norm R (embedTail (X 0 : MvPowerSeries (Fin 1) ℂ)) = R 1 := by
  rw [l1Norm_embedTail, l1Norm_X]
  rfl

/-! Splitting off the terms of degree `< k` in `z₁`. -/

example (Φ : MvPowerSeries (Fin 3) ℂ) : Φ = X 0 ^ 2 * shiftZ1 Φ 2 + truncZ1 Φ 2 :=
  eq_X_pow_mul_shiftZ1_add_truncZ1 Φ 2

example (Φ : MvPowerSeries (Fin 3) ℂ) : shiftZ1 (Φ * X 0 ^ 4) 4 = Φ :=
  shiftZ1_mul_X_pow Φ 4

/-! Division by `z₁² - L` when `‖L‖_R < R₀²`: existence, and uniqueness of the quotient. -/

example {R : Fin 2 → ℝ} (hR : ∀ i, 0 < R i) {G L : MvPowerSeries (Fin 2) ℂ}
    (hG : HasL1Bound R G) (hL : HasL1Bound R L) (hsmall : l1Norm R L < R 0 ^ 2) :
    ∃ Q r : MvPowerSeries (Fin 2) ℂ, HasL1Bound R Q ∧ HasL1Bound R r ∧
      (∀ j, 2 ≤ j → z1Coeff r j = 0) ∧ G = Q * (X 0 ^ 2 - L) + r :=
  exists_division_of_l1Norm_lt hR hG hL hsmall

example {R : Fin 2 → ℝ} (hR : ∀ i, 0 < R i) {L Q₁ Q₂ r₁ r₂ G : MvPowerSeries (Fin 2) ℂ}
    (hL : HasL1Bound R L) (hsmall : l1Norm R L < R 0 ^ 2) (hQ₁ : HasL1Bound R Q₁)
    (hQ₂ : HasL1Bound R Q₂) (hr₁ : ∀ j, 2 ≤ j → z1Coeff r₁ j = 0)
    (hr₂ : ∀ j, 2 ≤ j → z1Coeff r₂ j = 0) (h₁ : G = Q₁ * (X 0 ^ 2 - L) + r₁)
    (h₂ : G = Q₂ * (X 0 ^ 2 - L) + r₂) : Q₁ = Q₂ := by
  have h := eq_zero_of_mul_X_pow_sub_eq hR hL hsmall (hQ₁.sub (fun i => (hR i).le) hQ₂)
    (B := r₂ - r₁) (fun j hj => by rw [z1Coeff_sub, hr₁ j hj, hr₂ j hj, sub_self])
    (by linear_combination h₂ - h₁)
  exact sub_eq_zero.1 h

/-! For positive radii, shifting `z₁³` by `z₁²` gives a series of weighted norm at most `(R₀²)⁻¹`
times that of `z₁³`. -/

example {R : Fin 2 → ℝ} (hR : ∀ i, 0 < R i) :
    l1Norm R (shiftZ1 (X 0 ^ 3 : MvPowerSeries (Fin 2) ℂ) 2) ≤
      (R 0 ^ 2)⁻¹ * l1Norm R (X 0 ^ 3 : MvPowerSeries (Fin 2) ℂ) :=
  l1Norm_shiftZ1_le hR (hasL1Bound_X_zero_pow R 3) 2

/-! Shrinking the polyradius: by `θ` in the `w`-direction for `w₀`, which has no pure power of
`z₁`, and by `σ` in the `z₁`-direction for `z₁³`, which has degree `3` in `z₁`. -/

example {R : Fin 2 → ℝ} (hR : ∀ i, 0 ≤ R i) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    l1Norm (Fin.cons (R 0) fun i => θ * R i.succ) (X 1 : MvPowerSeries (Fin 2) ℂ) ≤
      θ * l1Norm R (X 1 : MvPowerSeries (Fin 2) ℂ) := by
  refine l1Norm_shrink_tail_le hR (hasL1Bound_X 1 R) hθ0 hθ1 fun m hm => ?_
  rw [coeff_X, ite_ne_right_iff] at hm
  rw [hm.1]
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp [Finsupp.tail_apply] at h0

example {R : Fin 2 → ℝ} (hR : ∀ i, 0 ≤ R i) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    l1Norm (Fin.cons (σ * R 0) (Fin.tail R)) (X 0 ^ 3 : MvPowerSeries (Fin 2) ℂ) ≤
      σ ^ 3 * l1Norm R (X 0 ^ 3 : MvPowerSeries (Fin 2) ℂ) := by
  refine l1Norm_shrink_head_le hR (hasL1Bound_X_zero_pow R 3) hσ0 hσ1 fun m hm => ?_
  rw [coeff_X_pow, ite_ne_right_iff] at hm
  simp [hm.1]

end MathlibExtTest.SeveralComplexVariables
