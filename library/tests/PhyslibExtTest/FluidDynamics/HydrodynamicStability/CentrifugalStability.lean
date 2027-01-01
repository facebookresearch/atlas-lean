/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.HydrodynamicStability.CentrifugalStability
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the centrifugal stability condition

## i. Overview

Axisymmetric normal modes are those of `AxisymmetricSwirlMode`, defined by a boundary-value problem
whose derivation from the linearised Euler equations is not formalised. The stability condition is
applied to such modes with a nonzero growth rate, once
with its hypothesis as stated and once for a uniform rotation, where the Rayleigh discriminant is
`4 * ω ^ 2`.

Two explicit modes on `[√π, √(2 * π)]` with axial wavenumber `1` share the amplitude
`sin (r ^ 2) / r`. For the first the Rayleigh discriminant is `4 * r ^ 2 + 1` and `s = I`, so the
hypotheses of the condition can hold together. For the second the Rayleigh discriminant is
`-(4 * r ^ 2 + 1)` and `s = 1`, so the conclusion `s.re = 0` can fail when the discriminant is
negative.

## ii. Key results

- `mode_sin`: if `s ≠ 0`, the angular velocity is continuously differentiable on `[√π, √(2 * π)]`
  and its Rayleigh discriminant there is `-s ^ 2 * (4 * r ^ 2 + 1)`, then `sin (r ^ 2) / r` is an
  axisymmetric normal mode with axial wavenumber `1` and growth rate `s`.

## iii. Table of contents

- A. Applications of the condition
- B. Explicit modes
-/

open Set FluidDynamics.HydrodynamicStability

namespace PhyslibExtTest.FluidDynamics.HydrodynamicStability.CentrifugalStability

/-! ### A. Applications of the condition -/

/-- An axisymmetric normal mode with nonzero growth rate `s` has `s.re = 0` when the Rayleigh
discriminant is nonnegative on `[R₁, R₂]`. -/
example {R₁ R₂ k : ℝ} {Ω : ℝ → ℝ} {s : ℂ} {u : ℝ → ℂ} (h : AxisymmetricSwirlMode R₁ R₂ k Ω s u)
    (hΦ : ∀ r ∈ Icc R₁ R₂, 0 ≤ rayleighDiscriminant R₁ R₂ Ω r) : s.re = 0 :=
  h.re_eq_zero hΦ

/-- An axisymmetric normal mode with nonzero growth rate `s` of a uniform rotation, with constant
angular velocity `ω`, has `s.re = 0`. -/
example {R₁ R₂ k ω : ℝ} {s : ℂ} {u : ℝ → ℂ}
    (h : AxisymmetricSwirlMode R₁ R₂ k (fun _ => ω) s u) : s.re = 0 := by
  refine h.re_eq_zero fun r hr => ?_
  have hr0 : 0 < r := h.pos.trans_le hr.1
  have h1 : rayleighDiscriminant R₁ R₂ (fun _ => ω) r = 4 * ω ^ 2 := by
    rw [rayleighDiscriminant, ((hasDerivAt_pow 4 r).mul_const (ω ^ 2)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc h.lt r hr)]
    field_simp
    norm_num
    ring
  rw [h1]
  positivity

/-! ### B. Explicit modes -/

/-- The inner radius `√π` is smaller than the outer radius `√(2 * π)`. -/
private lemma sqrt_lt : √Real.pi < √(2 * Real.pi) :=
  Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_pos])

/-- Let `s ≠ 0`, let `Ω` be continuously differentiable on `[√π, √(2 * π)]` and suppose that its
Rayleigh discriminant there is `-s ^ 2 * (4 * r ^ 2 + 1)`. Then `sin (r ^ 2) / r`, taken as a
complex-valued function, is an axisymmetric normal mode on `[√π, √(2 * π)]` with axial wavenumber
`1` and growth rate `s`. -/
private lemma mode_sin {Ω : ℝ → ℝ} {s : ℂ} (hs : s ≠ 0)
    (hΩ : ContDiffOn ℝ 1 Ω (Icc √Real.pi √(2 * Real.pi)))
    (hΦ : ∀ r ∈ Icc √Real.pi √(2 * Real.pi),
      (rayleighDiscriminant √Real.pi √(2 * Real.pi) Ω r : ℂ) = -s ^ 2 * (4 * (r : ℂ) ^ 2 + 1)) :
    AxisymmetricSwirlMode √Real.pi √(2 * Real.pi) 1 Ω s
      (fun r => ((Real.sin (r ^ 2) / r : ℝ) : ℂ)) := by
  have hR : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hUD := uniqueDiffOn_Icc sqrt_lt
  have d1 : ∀ r ∈ Icc √Real.pi √(2 * Real.pi),
      derivWithin (fun r : ℝ => ((Real.sin (r ^ 2) / r : ℝ) : ℂ)) (Icc √Real.pi √(2 * Real.pi)) r
        = ((2 * Real.cos (r ^ 2) - Real.sin (r ^ 2) / r ^ 2 : ℝ) : ℂ) := fun r hr => by
    have hr0 : r ≠ 0 := (hR.trans_le hr.1).ne'
    refine HasDerivWithinAt.derivWithin ?_ (hUD r hr)
    refine (HasDerivAt.ofReal_comp ?_).hasDerivWithinAt
    refine ((hasDerivAt_pow 2 r).sin.fun_div (hasDerivAt_id' r) hr0).congr_deriv ?_
    field_simp
    norm_num
    ring
  refine ⟨hR, sqrt_lt, hΩ, ?_, hs, fun r hr => ?_, ?_, ?_, ?_⟩
  · refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
    exact (Real.contDiff_sin.comp (contDiff_id.pow 2)).contDiffOn.div contDiffOn_id
      fun r hr => (hR.trans_le hr.1).ne'
  · have hr0 : r ≠ 0 := (hR.trans_le hr.1).ne'
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0
    have d2 : iteratedDerivWithin 2 (fun r : ℝ => ((Real.sin (r ^ 2) / r : ℝ) : ℂ))
        (Icc √Real.pi √(2 * Real.pi)) r = ((-4 * r * Real.sin (r ^ 2) - 2 * Real.cos (r ^ 2) / r
          + 2 * Real.sin (r ^ 2) / r ^ 3 : ℝ) : ℂ) := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr d1 (d1 r hr)]
      refine HasDerivWithinAt.derivWithin ?_ (hUD r hr)
      refine (HasDerivAt.ofReal_comp ?_).hasDerivWithinAt
      refine (((hasDerivAt_pow 2 r).cos.const_mul 2).fun_sub
        ((hasDerivAt_pow 2 r).sin.fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr0))).congr_deriv ?_
      field_simp
      norm_num
      ring
    rw [d2, d1 r hr, hΦ r hr]
    push_cast
    field_simp
    ring
  · simp [Real.sq_sqrt Real.pi_pos.le]
  · have h1 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [Real.sq_sqrt h1, Real.sin_two_pi, zero_div, Complex.ofReal_zero]
  · have h1 : (0 : ℝ) ≤ 3 * Real.pi / 2 := by positivity
    refine ⟨√(3 * Real.pi / 2), ⟨Real.sqrt_le_sqrt (by linarith [Real.pi_pos]),
      Real.sqrt_le_sqrt (by linarith [Real.pi_pos])⟩, ?_⟩
    have h2 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [Real.sq_sqrt h1, h2, Complex.ofReal_ne_zero]
    exact div_ne_zero (by norm_num) (Real.sqrt_pos.2 (by positivity)).ne'

/-- Let `0 < R₁ < R₂`, let `Ω x ^ 2 = W x` on `[R₁, R₂]` and let `r` be a point of `[R₁, R₂]`. If
the function `x ↦ x ^ 4 * W x` on the real line has the ordinary two-sided derivative `r ^ 3 * p` at
`r`, also when `r` is an endpoint, then the Rayleigh discriminant of `Ω` at `r` is `p`. The
discriminant is defined with the derivative within `[R₁, R₂]`, which the ordinary derivative
determines. -/
private lemma rayleighDiscriminant_eq {R₁ R₂ r p : ℝ} {Ω W : ℝ → ℝ} (h0 : 0 < R₁) (h : R₁ < R₂)
    (hr : r ∈ Icc R₁ R₂) (hW : ∀ x ∈ Icc R₁ R₂, Ω x ^ 2 = W x)
    (hp : HasDerivAt (fun x => x ^ 4 * W x) (r ^ 3 * p) r) :
    rayleighDiscriminant R₁ R₂ Ω r = p := by
  rw [rayleighDiscriminant, derivWithin_congr (fun x hx => by rw [hW x hx]) (by rw [hW r hr]),
    hp.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h r hr)]
  exact mul_div_cancel_left₀ p (pow_ne_zero 3 (h0.trans_le hr.1).ne')

/-- The hypotheses of the stability condition can hold together: some angular velocity on
`[√π, √(2 * π)]` has a nonnegative Rayleigh discriminant there and an axisymmetric normal mode with
axial wavenumber `1` and growth rate `I`. The proof uses `Ω r = √(1 / 4 + 2 * r ^ 2 / 3)`. -/
example : ∃ (Ω : ℝ → ℝ) (u : ℝ → ℂ),
    AxisymmetricSwirlMode √Real.pi √(2 * Real.pi) 1 Ω Complex.I u ∧
      ∀ r ∈ Icc √Real.pi √(2 * Real.pi),
        0 ≤ rayleighDiscriminant √Real.pi √(2 * Real.pi) Ω r := by
  have hΦ : ∀ r ∈ Icc √Real.pi √(2 * Real.pi), rayleighDiscriminant √Real.pi √(2 * Real.pi)
      (fun r => √(1 / 4 + 2 * r ^ 2 / 3)) r = 4 * r ^ 2 + 1 := fun r hr => by
    refine rayleighDiscriminant_eq (W := fun r => 1 / 4 + 2 * r ^ 2 / 3)
      (Real.sqrt_pos.2 Real.pi_pos) sqrt_lt hr (fun x _ => Real.sq_sqrt (by positivity)) ?_
    refine ((hasDerivAt_pow 4 r).fun_mul
      ((((hasDerivAt_pow 2 r).const_mul 2).div_const 3).const_add (1 / 4))).congr_deriv ?_
    norm_num
    ring
  refine ⟨fun r => √(1 / 4 + 2 * r ^ 2 / 3), _,
    mode_sin Complex.I_ne_zero ?_ fun r hr => ?_, fun r hr => ?_⟩
  · exact (ContDiff.sqrt (by fun_prop) fun r => by positivity).contDiffOn
  · rw [hΦ r hr, Complex.I_sq]
    push_cast
    ring
  · rw [hΦ r hr]
    positivity

/-- The conclusion `s.re = 0` can fail without the hypothesis on the Rayleigh discriminant: some
angular velocity on `[√π, √(2 * π)]` has a negative Rayleigh discriminant there and an
axisymmetric normal mode with axial wavenumber `1` and growth rate `1`. The proof uses
`Ω r = √(400 / r ^ 4 - 1 / 4 - 2 * r ^ 2 / 3)`. -/
example : ∃ (Ω : ℝ → ℝ) (u : ℝ → ℂ),
    AxisymmetricSwirlMode √Real.pi √(2 * Real.pi) 1 Ω 1 u ∧
      ∀ r ∈ Icc √Real.pi √(2 * Real.pi),
        rayleighDiscriminant √Real.pi √(2 * Real.pi) Ω r < 0 := by
  have hR : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hW : ∀ r ∈ Icc √Real.pi √(2 * Real.pi), 0 < 400 / r ^ 4 - 1 / 4 - 2 * r ^ 2 / 3 := by
    intro r hr
    have hr0 : 0 < r := hR.trans_le hr.1
    have h1 : r ^ 2 ≤ 8 := by
      have h2 := pow_le_pow_left₀ hr0.le hr.2 2
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith [Real.pi_le_four]
    have h3 : r ^ 4 ≤ 64 := by nlinarith [sq_nonneg r]
    have h4 : 400 / 64 ≤ 400 / r ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
    linarith
  have hΦ : ∀ r ∈ Icc √Real.pi √(2 * Real.pi), rayleighDiscriminant √Real.pi √(2 * Real.pi)
      (fun r => √(400 / r ^ 4 - 1 / 4 - 2 * r ^ 2 / 3)) r = -(4 * r ^ 2 + 1) := fun r hr => by
    have hr0 : r ≠ 0 := (hR.trans_le hr.1).ne'
    refine rayleighDiscriminant_eq (W := fun r => 400 / r ^ 4 - 1 / 4 - 2 * r ^ 2 / 3)
      hR sqrt_lt hr (fun x hx => Real.sq_sqrt (hW x hx).le) ?_
    refine ((hasDerivAt_pow 4 r).fun_mul ((((hasDerivAt_const r 400).fun_div (hasDerivAt_pow 4 r)
      (pow_ne_zero 4 hr0)).sub_const (1 / 4)).fun_sub
        (((hasDerivAt_pow 2 r).const_mul 2).div_const 3))).congr_deriv ?_
    field_simp
    norm_num
    ring
  refine ⟨fun r => √(400 / r ^ 4 - 1 / 4 - 2 * r ^ 2 / 3), _,
    mode_sin one_ne_zero ?_ fun r hr => ?_, fun r hr => ?_⟩
  · refine ContDiffOn.sqrt ?_ fun r hr => (hW r hr).ne'
    have h1 : ∀ r ∈ Icc √Real.pi √(2 * Real.pi), r ^ 4 ≠ 0 := fun r hr =>
      pow_ne_zero 4 (hR.trans_le hr.1).ne'
    exact ((contDiffOn_const.div (by fun_prop) h1).sub contDiffOn_const).sub (by fun_prop)
  · rw [hΦ r hr]
    push_cast
    ring
  · rw [hΦ r hr]
    nlinarith [sq_nonneg r]

#print axioms AxisymmetricSwirlMode.re_eq_zero
#print axioms AxisymmetricSwirlMode.sq_im_eq_zero_and_sq_re_nonpos
#print axioms AxisymmetricSwirlMode.sq_mul_integral_eq
#print axioms AxisymmetricSwirlMode.wavenumber_ne_zero

end PhyslibExtTest.FluidDynamics.HydrodynamicStability.CentrifugalStability
