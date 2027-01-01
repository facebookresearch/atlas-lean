/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannEuler

/-!
# Energy inequalities for a forced Neumann step

Testing by the new value gives an estimate valid even when the old value has no
L² gradient. If the old value does have one, testing by the increment gives a second
estimate with a full squared difference quotient after division by the time step.
-/

open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

variable {n : ℕ} {U : Set (E n)} {x f y : ScalarL2 U} {g d : Grad U}

private theorem increment_le (f x y : ScalarL2 U) (s : ℝ) (hs : 0 ≤ s) :
    2 * s * ⟪f, y⟫ ≤ s * (‖f‖ ^ 2 + ‖x‖ ^ 2) + 2 * s ^ 2 * ‖f‖ ^ 2 + ‖y - x‖ ^ 2 / 2 := by
  have h := sq_nonneg ‖f - x‖
  have k := sq_nonneg ‖(2 * s) • f - (y - x)‖
  rw [norm_sub_sq_real] at h
  rw [norm_sub_sq_real, real_inner_smul_left, inner_sub_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at k
  linarith only [mul_nonneg hs h, k]

/-- For step size `a h` with `a > 0` and `0 < h ≤ 1`, the new squared norm plus
half the squared increment and twice the step size times the gradient energy is
bounded by `(1 + a h)` times the old squared norm and a forcing term of order `h`. -/
public theorem IsStep.energy {a h : ℝ} (e : IsStep (a * h) x f y g)
    (ha : 0 < a) (hh : 0 < h) (hh' : h ≤ 1) :
    ‖y‖ ^ 2 + ‖y - x‖ ^ 2 / 2 + 2 * (a * h) * ‖g‖ ^ 2 ≤
      (1 + a * h) * ‖x‖ ^ 2 + (a + 2 * a ^ 2) * h * ‖f‖ ^ 2 := by
  have ht := e.eqn _ _ e.weak
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x] at ht
  have h₁ := increment_le f x y (a * h) (by positivity)
  rw [norm_sub_sq_real] at h₁ ⊢
  linarith only [ht, h₁, mul_le_mul_of_nonneg_right (show h ^ 2 ≤ h by nlinarith)
    (show 0 ≤ a ^ 2 * ‖f‖ ^ 2 by positivity)]

/-- If the old value has an L² weak gradient `d`, a step of size `a h` with
`a, h > 0` controls the squared difference quotient times `h` and the increase in
gradient energy times `a` by `a² h` times the squared norm of the forcing. -/
public theorem IsStep.gradient_energy {a h : ℝ} (e : IsStep (a * h) x f y g)
    (ha : 0 < a) (hh : 0 < h) (hx : HasGradient x d) :
    h * ‖h⁻¹ • (y - x)‖ ^ 2 + a * ‖g‖ ^ 2 ≤ a * ‖d‖ ^ 2 + a ^ 2 * h * ‖f‖ ^ 2 := by
  have ht := e.eqn _ _ e.weak
  have ht' := e.eqn _ _ hx
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x] at ht
  rw [real_inner_self_eq_norm_sq] at ht'
  have h₁ := sq_nonneg ‖(a * h) • f - (y - x)‖
  rw [norm_sub_sq_real, real_inner_smul_left, inner_sub_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, norm_sub_sq_real] at h₁
  have h₂ := sq_nonneg ‖g - d‖
  rw [norm_sub_sq_real] at h₂
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real]
  field_simp
  linarith only [h₁, mul_nonneg (mul_pos ha hh).le h₂, ht, ht']

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
