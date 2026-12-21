/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.EulerLagrange

/-!
# Euler–Lagrange definition checks

Focused checks for `MathlibExt.Analysis.Calculus.EulerLagrange`: the two partial derivatives of a
Lagrangian on simple Lagrangians, the regularity carried by `IsVariationalExtremum`, its
non-vacuity (every continuously differentiable path is a variational extremum of the zero
Lagrangian), and `euler_lagrange_equation` applied to the harmonic-oscillator Lagrangian.

These are elaboration and non-vacuity checks, not new results.
-/

namespace MathlibExtTest.Analysis.Calculus.EulerLagrange

open MathlibExt.Analysis.EulerLagrangeWanted.Analysis

/-- The position partial of the Lagrangian `L(t, y, v) = y` is `1`. -/
theorem lagrangianPartialX_position (x : ℝ → ℝ) (t : ℝ) :
    lagrangianPartialX (fun _ y _ => y) x t = 1 := by
  simp [lagrangianPartialX]

/-- The position partial of the Lagrangian `L(t, y, v) = v` is `0`. -/
theorem lagrangianPartialX_velocity (x : ℝ → ℝ) (t : ℝ) :
    lagrangianPartialX (fun _ _ v => v) x t = 0 := by
  simp [lagrangianPartialX]

/-- The velocity partial of the Lagrangian `L(t, y, v) = v` is `1`. -/
theorem lagrangianPartialV_velocity (x : ℝ → ℝ) (t : ℝ) :
    lagrangianPartialV (fun _ _ v => v) x t = 1 := by
  simp [lagrangianPartialV]

/-- The velocity partial of the Lagrangian `L(t, y, v) = y` is `0`. -/
theorem lagrangianPartialV_position (x : ℝ → ℝ) (t : ℝ) :
    lagrangianPartialV (fun _ y _ => y) x t = 0 := by
  simp [lagrangianPartialV]

/-- A variational extremum is continuously differentiable. -/
theorem contDiff_of_isVariationalExtremum {a b : ℝ} {L : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (h : IsVariationalExtremum a b L x) : ContDiff ℝ 1 x :=
  h.1

/-- Every continuously differentiable path is a variational extremum of the zero Lagrangian. -/
theorem isVariationalExtremum_zero (a b : ℝ) {x : ℝ → ℝ} (hx : ContDiff ℝ 1 x) :
    IsVariationalExtremum a b (fun _ _ _ => 0) x := by
  refine ⟨hx, fun _ _ _ _ => ?_⟩
  simp

/-- A twice continuously differentiable variational extremum of the harmonic-oscillator action,
with Lagrangian `L(t, y, v) = v ^ 2 / 2 - y ^ 2 / 2`, satisfies `x'' = -x` on the interval. -/
theorem deriv_deriv_eq_neg_of_isVariationalExtremum {a b : ℝ} {x : ℝ → ℝ} (hab : a < b)
    (hx : ContDiff ℝ 2 x)
    (hxe : IsVariationalExtremum a b (fun _ y v => v ^ 2 / 2 - y ^ 2 / 2) x) :
    ∀ t ∈ Set.Ioo a b, deriv (deriv x) t = -x t := by
  intro t ht
  have hX : lagrangianPartialX (fun _ y v => v ^ 2 / 2 - y ^ 2 / 2) x t = -x t := by
    simp [lagrangianPartialX]
  have hV : lagrangianPartialV (fun _ y v => v ^ 2 / 2 - y ^ 2 / 2) x = deriv x := by
    funext s
    simp [lagrangianPartialV]
  have h := euler_lagrange_equation _ x hab (by fun_prop) hx hxe t ht
  rw [hX, hV] at h
  exact h.symm

end MathlibExtTest.Analysis.Calculus.EulerLagrange
