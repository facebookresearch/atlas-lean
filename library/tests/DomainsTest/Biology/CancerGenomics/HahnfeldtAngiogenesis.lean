/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.HahnfeldtAngiogenesis

/-!
# Tests for the Hahnfeldt field on the angiogenic square

A concrete instance `a = 1`, `c = 4`, `d = 1` (side `b = (4 / 1) ^ (3 / 2) = 8`) exercises the side
of the square, the stationary corner, the inflow on each side, the divergence, the Jacobian, the
corner linearization and the flow.
-/

open Real Set

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.HahnfeldtAngiogenesis

open Domains.Biology.CancerGenomics.HahnfeldtAngiogenesis

/-- Rates `a = 1`, `c = 4`, `d = 1`: a non-vacuity witness for `Params`. -/
noncomputable def p₀ : Params := ⟨1, 4, 1, one_pos, one_pos, by norm_num⟩

/-- The side is `b = (c / d) ^ (3 / 2) = 8`, not `(c / d) ^ (2 / 3)`. -/
theorem p₀_b : p₀.b = 8 := by
  change ((4 : ℝ) / 1) ^ ((3 : ℝ) / 2) = 8
  rw [div_one, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem p₀_b_ne : p₀.b ≠ (4 : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [p₀_b]
  have : (4 : ℝ) ^ ((2 : ℝ) / 3) < 4 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 4 by norm_num)
      (show (2 : ℝ) / 3 < 1 by norm_num)
  linarith

theorem two_rpow_two_thirds_lt : (2 : ℝ) ^ ((2 : ℝ) / 3) < 2 := by
  simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) / 3 < 1 by norm_num)

theorem eight_rpow_two_thirds : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (3 : ℝ) * (2 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- The corner `(8, 8)` is stationary. -/
example : p₀.G (8, 8) = (0, 0) := by
  simpa [p₀_b] using p₀.G_corner

/-- The diagonal point `(4, 4)` is not stationary. -/
example : p₀.G (4, 4) ≠ (0, 0) := by
  rw [Ne, p₀.G_eq_zero_iff (by norm_num) (by norm_num), p₀_b]
  norm_num

/-- The unique positive equilibrium. -/
example {z : ℝ × ℝ} (hx : 0 < z.1) (hθ : 0 < z.2) (h : p₀.G z = (0, 0)) : z = (8, 8) := by
  simpa [p₀_b] using (p₀.G_eq_zero_iff hx hθ).1 h

/-! ### Inflow at explicit boundary points -/

example : (1, 2) ∈ p₀.edge₁ := by norm_num [Params.edge₁, p₀_b]
example : (2, 8) ∈ p₀.edge₂ := by norm_num [Params.edge₂, p₀_b]
example : (8, 2) ∈ p₀.edge₃ := by norm_num [Params.edge₃, p₀_b]
example : (2, 1) ∈ p₀.edge₄ := by norm_num [Params.edge₄, p₀_b]

example : p₀.outwardNormal (1, 2) = (-1, 0) := by simp [Params.outwardNormal]
example : p₀.outwardNormal (2, 8) = (0, 1) := by simp [Params.outwardNormal, p₀_b]
example : p₀.outwardNormal (8, 2) = (1, 0) := by simp [Params.outwardNormal, p₀_b]
example : p₀.outwardNormal (2, 1) = (0, -1) := by simp [Params.outwardNormal, p₀_b]

/-- Left side: `-G · ν = a log θ = log 2 > 0`. -/
example : p₀.inflowSpeed (1, 2) = Real.log 2 ∧ 0 < p₀.inflowSpeed (1, 2) := by
  have h : p₀.inflowSpeed (1, 2) = Real.log 2 := by
    rw [p₀.inflowSpeed_of_mem_edge₁ (by norm_num [Params.edge₁, p₀_b])]
    simp [p₀]
  exact ⟨h, h ▸ Real.log_pos (by norm_num)⟩

/-- Top side: `-G · ν = d b x ^ (2 / 3) - c x = 8 · 2 ^ (2 / 3) - 8 > 0`. -/
example : p₀.inflowSpeed (2, 8) = 8 * (2 : ℝ) ^ ((2 : ℝ) / 3) - 8 ∧
    0 < p₀.inflowSpeed (2, 8) := by
  have h : p₀.inflowSpeed (2, 8) = 8 * (2 : ℝ) ^ ((2 : ℝ) / 3) - 8 := by
    rw [p₀.inflowSpeed_of_mem_edge₂ (by norm_num [Params.edge₂, p₀_b]), p₀_b]
    simp [p₀]
    ring
  refine ⟨h, ?_⟩
  rw [h]
  have : (1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-- Right side: `-G · ν = -a b log (θ / b) = 8 log 4 > 0`. -/
example : p₀.inflowSpeed (8, 2) = 8 * Real.log 4 ∧ 0 < p₀.inflowSpeed (8, 2) := by
  have h : p₀.inflowSpeed (8, 2) = 8 * Real.log 4 := by
    rw [p₀.inflowSpeed_of_mem_edge₃ (by norm_num [Params.edge₃, p₀_b]), p₀_b]
    simp only [p₀, one_mul]
    rw [show (2 : ℝ) / 8 = 4⁻¹ by norm_num, Real.log_inv]
    ring
  exact ⟨h, h ▸ mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩

/-- Bottom side: `-G · ν = c x - d x ^ (2 / 3) = 8 - 2 ^ (2 / 3) > 0`. -/
example : p₀.inflowSpeed (2, 1) = 8 - (2 : ℝ) ^ ((2 : ℝ) / 3) ∧ 0 < p₀.inflowSpeed (2, 1) := by
  have h : p₀.inflowSpeed (2, 1) = 8 - (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [p₀.inflowSpeed_of_mem_edge₄ (by norm_num [Params.edge₄, p₀_b])]
    simp [p₀]
    norm_num
  exact ⟨h, by rw [h]; linarith [two_rpow_two_thirds_lt]⟩

/-- The general inflow theorem applies away from the corners. -/
example : 0 < p₀.inflowSpeed (1, 2) := by
  refine p₀.inflowSpeed_pos ⟨⟨⟨le_rfl, ?_⟩, ?_, ?_⟩, fun h => lt_irrefl (1 : ℝ) h.1.1⟩ ?_ <;>
    norm_num [p₀_b]

/-- At the stationary corner there is no inflow. -/
example : p₀.inflowSpeed (8, 8) = 0 := by
  have h := p₀.G_corner
  rw [p₀_b] at h
  simp [Params.inflowSpeed, h]

/-! ### Divergence and linearization -/

/-- `div G(8, 8) = a (log 1 - 1) - d 8 ^ (2 / 3) = -1 - 4 = -5 = -(a + c)`. -/
example : p₀.divG (8, 8) = -5 := by
  simp [Params.divG, p₀, eight_rpow_two_thirds]
  norm_num

/-- `div G(1, 1) = -a - d = -2`. -/
example : p₀.divG (1, 1) = -2 := by
  simp [Params.divG, p₀]
  norm_num

/-- The divergence is the trace of the derivative at `(8, 8)`. -/
example : (fderiv ℝ p₀.G (8, 8) (1, 0)).1 + (fderiv ℝ p₀.G (8, 8) (0, 1)).2 = -5 := by
  rw [p₀.divergence_G (by norm_num) (by norm_num)]
  simp [Params.divG, p₀, eight_rpow_two_thirds]
  norm_num

/-- The corner linearization has matrix `[[-1, 1], [4 / 3, -4]]`. -/
example : p₀.cornerLinearization (1, 0) = (-1, 4 / 3) ∧
    p₀.cornerLinearization (0, 1) = (1, -4) := by
  simp [Params.cornerLinearization_apply, p₀]

/-- The discriminant `a² + c² - (2 / 3) a c` is `43 / 3`. -/
example : p₀.cornerDiscriminant = 43 / 3 := by
  simp [Params.cornerDiscriminant, p₀]
  norm_num

/-- `μ₊ = (-5 + √(43 / 3)) / 2` is an eigenvalue, and it is negative. -/
example : (∃ v : ℝ × ℝ, v ≠ 0 ∧ p₀.cornerLinearization v = p₀.cornerEigenvalueSlow • v) ∧
    p₀.cornerEigenvalueSlow < 0 :=
  ⟨(p₀.cornerLinearization_eigenvalue_iff _).2 (Or.inl rfl), p₀.cornerEigenvalue_neg.2⟩

/-- `0` is not an eigenvalue of the corner linearization. -/
example : ¬ ∃ v : ℝ × ℝ, v ≠ 0 ∧ p₀.cornerLinearization v = (0 : ℝ) • v := by
  rw [p₀.cornerLinearization_eigenvalue_iff]
  have h := p₀.cornerEigenvalue_neg
  rintro (h0 | h0) <;> linarith [h.1, h.2]

/-! ### The Jacobian -/

theorem eight_rpow_neg_one_third : (8 : ℝ) ^ (-(1 : ℝ) / 3) = 1 / 2 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (3 : ℝ) * (-(1 : ℝ) / 3) = -1 by norm_num, Real.rpow_neg_one]
  norm_num

/-- At the corner `(8, 8)` the Jacobian matrix is `[[-1, 1], [4 / 3, -4]]`. -/
example : p₀.jacobian (8, 8) (1, 0) = (-1, 4 / 3) ∧ p₀.jacobian (8, 8) (0, 1) = (1, -4) := by
  simp only [Params.jacobian_apply, eight_rpow_neg_one_third, eight_rpow_two_thirds]
  norm_num [p₀]

/-- At the stationary corner the Jacobian is the corner linearization. -/
example : p₀.jacobian (8, 8) = p₀.cornerLinearization := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [Params.jacobian_apply, Params.cornerLinearization_apply, eight_rpow_neg_one_third,
    eight_rpow_two_thirds, Prod.mk.injEq]
  norm_num [p₀]

/-- Away from the corner the Jacobian differs: at `(1, 1)` it is `[[-1, 1], [10 / 3, -1]]`. -/
example : p₀.jacobian (1, 1) (1, 0) = (-1, 10 / 3) ∧ p₀.jacobian (1, 1) (0, 1) = (1, -1) := by
  simp only [Params.jacobian_apply]
  norm_num [p₀]

/-- `G` has derivative `p₀.jacobian (1, 1)` at `(1, 1)`. -/
example : HasFDerivAt p₀.G (p₀.jacobian (1, 1)) (1, 1) := p₀.hasFDerivAt_G one_pos one_pos

/-! ### The flow -/

example (σ : ℝ × ℝ) : p₀.flow 0 σ = σ := p₀.flow_zero σ

/-- The stationary corner is a fixed point of the flow. -/
example : p₀.flow 3 (8, 8) = (8, 8) := by
  simpa [p₀_b] using p₀.flow_corner 3

/-- A trajectory from the left side stays in `[1, 8]²`. -/
example : p₀.flow 5 (1, 2) ∈ Icc (1 : ℝ) 8 ×ˢ Icc (1 : ℝ) 8 := by
  have h := p₀.flow_mem_closedSquare (σ := (1, 2))
    (by simp [Params.closedSquare, p₀_b]; norm_num) 5
  simpa [Params.closedSquare, p₀_b] using h

/-- At `τ = 0` the Jacobian factor is the inflow speed: `|J_Φ(0, (1, 2))| = log 2`. -/
example : p₀.jacobianAbs 0 (1, 2) = Real.log 2 := by
  rw [p₀.jacobianAbs_zero, p₀.inflowSpeed_of_mem_edge₁ (by norm_num [Params.edge₁, p₀_b])]
  simp [p₀]

end DomainsTest.Biology.CancerGenomics.HahnfeldtAngiogenesis
