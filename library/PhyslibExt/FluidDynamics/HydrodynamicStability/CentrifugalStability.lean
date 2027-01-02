/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Axisymmetric modes of the swirling-flow boundary-value problem: neutral when `Φ ≥ 0`

Here an axisymmetric normal mode of an inviscid swirling flow between two coaxial cylinders is, by
definition, a solution with a nonzero growth rate `s` of the boundary-value problem stated in the
overview below; the derivation of this problem from the linearised Euler equations is not
formalised. The main result is that every such mode has `s.re = 0` when the Rayleigh discriminant
`Φ` is nonnegative on `[R₁, R₂]`.

## i. Overview

Consider an inviscid, incompressible fluid of constant density between the cylinders `r = R₁` and
`r = R₂`, with `0 < R₁ < R₂`, rotating about their common axis with angular velocity `Ω r`. The
motivating ansatz seeks small axisymmetric disturbances proportional to `exp (s * t + i * k * z)`,
with a complex growth rate `s ≠ 0` and a real axial wavenumber `k`. Eliminating the pressure
and the other velocity components from the linearised equations leaves
`s ^ 2 * (u'' + u' / r - u / r ^ 2 - k ^ 2 * u) = k ^ 2 * Φ * u` for the amplitude `u` of the
radial velocity, together with `u R₁ = 0` and `u R₂ = 0`. Here
`Φ r = (d/dr) (r ^ 4 * Ω r ^ 2) / r ^ 3` is the Rayleigh discriminant. Since the circulation around
the circle of radius `r` is `2 * π * r ^ 2 * Ω r`, `Φ r` has the sign of the derivative of the
squared circulation at `r`; this physical reading is not formalised.

This reduction is not formalised here. The module takes the boundary-value problem for `u` as its
definition: for `0 < R₁ < R₂`, an angular velocity `Ω` continuously differentiable on `[R₁, R₂]`
and `s ≠ 0`, `AxisymmetricSwirlMode R₁ R₂ k Ω s u` records a solution `u` that is twice
continuously differentiable on `[R₁, R₂]`, vanishes at `R₁` and `R₂` and is nonzero at some point
of `[R₁, R₂]`. All derivatives are taken within `[R₁, R₂]`, so they are one-sided at the cylinders.
The definition accepts every real wavenumber `k`, `0` included, but no mode exists with `k = 0`;
this is `AxisymmetricSwirlMode.wavenumber_ne_zero`.

The main result is that if `Φ` is nonnegative on `[R₁, R₂]`, then every such mode has `s.re = 0`.
This is the sufficient half, for axisymmetric normal modes, of Rayleigh's circulation criterion.
This module formalises no converse, no general criterion for instability and
no existence of growing modes. The integral identity below does not assume a sign for `Φ`, so it
also constrains `s ^ 2` when `Φ` is negative somewhere.

For the proof, write `D = u' + u / r`, so that `D' = u'' + u' / r - u / r ^ 2`. Multiplying the
equation by `r * conj u` and integrating by parts over `[R₁, R₂]` gives
`s ^ 2 * ∫ r * (|D| ^ 2 + k ^ 2 * |u| ^ 2) = -(k ^ 2 * ∫ r * (Φ * |u| ^ 2))`. The integral on the
left is positive, by an argument that uses no hypothesis `k ≠ 0`: otherwise `D` would vanish on
`[R₁, R₂]`, so `r * u` would be constant there, and it is zero at `R₁`. Hence `s ^ 2` is real and
not positive when `Φ` is nonnegative.

## ii. Key results

- `FluidDynamics.HydrodynamicStability.rayleighDiscriminant`: the function `Φ`.
- `FluidDynamics.HydrodynamicStability.AxisymmetricSwirlMode`: an axisymmetric normal mode with a
  nonzero growth rate, defined by the boundary-value problem above.
- `FluidDynamics.HydrodynamicStability.AxisymmetricSwirlMode.sq_mul_integral_eq`: the integral
  identity for `s ^ 2`.
- `FluidDynamics.HydrodynamicStability.AxisymmetricSwirlMode.re_eq_zero`: the growth rate of a mode
  is purely imaginary when `Φ` is nonnegative on `[R₁, R₂]`.

## iii. Table of contents

- A. The eigenvalue problem
- B. The integral identity
- C. The sufficient condition for stability
-/

@[expose] public section

namespace FluidDynamics.HydrodynamicStability

open Set

/-! ### A. The eigenvalue problem -/

/-- The Rayleigh discriminant of the angular velocity `Ω` on `[R₁, R₂]`: at `r` it is the derivative
of `x ↦ x ^ 4 * Ω x ^ 2` within `[R₁, R₂]`, divided by `r ^ 3`. The definition assumes nothing about
`Ω`, `R₁`, `R₂` or `r`. It uses Lean's total functions: `derivWithin` is zero where the function is
not differentiable within `[R₁, R₂]`, and division by zero gives zero. When `0 < R₁ < R₂`, `Ω` is
continuously differentiable on `[R₁, R₂]` and `r` lies in `[R₁, R₂]`, the derivative exists, is
one-sided at the endpoints, and `r ^ 3` is positive. -/
noncomputable def rayleighDiscriminant (R₁ R₂ : ℝ) (Ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  derivWithin (fun x => x ^ 4 * Ω x ^ 2) (Icc R₁ R₂) r / r ^ 3

/-- An axisymmetric normal mode of the swirling flow with angular velocity `Ω` between the cylinders
`r = R₁` and `r = R₂`, where `0 < R₁ < R₂`, with a real axial wavenumber `k` and a nonzero complex
growth rate `s`, defined by the boundary-value problem below; its derivation from the linearised
Euler equations is not formalised. The definition accepts `k = 0`, although no mode exists then
(`AxisymmetricSwirlMode.wavenumber_ne_zero`). The angular velocity is continuously differentiable
on `[R₁, R₂]`. The radial-velocity amplitude `u` is twice continuously differentiable on
`[R₁, R₂]`, satisfies `s ^ 2 * (u'' + u' / r - u / r ^ 2 - k ^ 2 * u) = k ^ 2 * Φ * u` at every
point of `[R₁, R₂]` (derivatives within `[R₁, R₂]`), where `Φ` is `rayleighDiscriminant R₁ R₂ Ω`,
vanishes at both cylinders and is not identically zero on `[R₁, R₂]`. -/
structure AxisymmetricSwirlMode (R₁ R₂ k : ℝ) (Ω : ℝ → ℝ) (s : ℂ) (u : ℝ → ℂ) : Prop where
  /-- The inner radius is positive. -/
  pos : 0 < R₁
  /-- The inner radius is strictly smaller than the outer radius. -/
  lt : R₁ < R₂
  /-- The angular velocity is continuously differentiable on `[R₁, R₂]`. -/
  contDiffOn_Ω : ContDiffOn ℝ 1 Ω (Icc R₁ R₂)
  /-- The amplitude is twice continuously differentiable on `[R₁, R₂]`. -/
  contDiffOn_u : ContDiffOn ℝ 2 u (Icc R₁ R₂)
  /-- The growth rate is nonzero. -/
  ne_zero : s ≠ 0
  /-- The equation for the radial-velocity amplitude on `[R₁, R₂]`. -/
  equation : ∀ r ∈ Icc R₁ R₂,
    s ^ 2 * (iteratedDerivWithin 2 u (Icc R₁ R₂) r + derivWithin u (Icc R₁ R₂) r / (r : ℂ)
      - u r / (r : ℂ) ^ 2 - (k : ℂ) ^ 2 * u r)
      = (k : ℂ) ^ 2 * (rayleighDiscriminant R₁ R₂ Ω r : ℂ) * u r
  /-- The amplitude vanishes at the inner cylinder. -/
  left : u R₁ = 0
  /-- The amplitude vanishes at the outer cylinder. -/
  right : u R₂ = 0
  /-- The amplitude is not identically zero on `[R₁, R₂]`. -/
  exists_ne_zero : ∃ r ∈ Icc R₁ R₂, u r ≠ 0

/-- If `0 < R₁ < R₂` and `Ω` is continuously differentiable on `[R₁, R₂]`, then its Rayleigh
discriminant is continuous on `[R₁, R₂]`. -/
lemma continuousOn_rayleighDiscriminant {R₁ R₂ : ℝ} {Ω : ℝ → ℝ} (h0 : 0 < R₁) (h : R₁ < R₂)
    (hΩ : ContDiffOn ℝ 1 Ω (Icc R₁ R₂)) :
    ContinuousOn (rayleighDiscriminant R₁ R₂ Ω) (Icc R₁ R₂) := by
  have h1 : ContDiffOn ℝ 1 (fun x => x ^ 4 * Ω x ^ 2) (Icc R₁ R₂) := by fun_prop
  exact (h1.continuousOn_derivWithin (uniqueDiffOn_Icc h) le_rfl).div (by fun_prop)
    fun r hr => pow_ne_zero 3 (h0.trans_le hr.1).ne'

namespace AxisymmetricSwirlMode

variable {R₁ R₂ k : ℝ} {Ω : ℝ → ℝ} {s : ℂ} {u : ℝ → ℂ}

/-! ### B. The integral identity -/

/-- For a mode in the sense of `AxisymmetricSwirlMode`, the function
`r * (|u' + u / r| ^ 2 + k ^ 2 * |u| ^ 2)` is continuous on `[R₁, R₂]`; the derivative `u'` is taken
within `[R₁, R₂]`. -/
lemma continuousOn_mul_normSq_add (h : AxisymmetricSwirlMode R₁ R₂ k Ω s u) :
    ContinuousOn (fun r : ℝ => r * (Complex.normSq (derivWithin u (Icc R₁ R₂) r + u r / (r : ℂ))
      + k ^ 2 * Complex.normSq (u r))) (Icc R₁ R₂) := by
  have hu : ContinuousOn u (Icc R₁ R₂) := h.contDiffOn_u.continuousOn
  have hu' : ContinuousOn (derivWithin u (Icc R₁ R₂)) (Icc R₁ R₂) :=
    h.contDiffOn_u.continuousOn_derivWithin (uniqueDiffOn_Icc h.lt) (by norm_num)
  have hD : ContinuousOn (fun r : ℝ => derivWithin u (Icc R₁ R₂) r + u r / (r : ℂ))
      (Icc R₁ R₂) :=
    hu'.add (hu.div (by fun_prop) fun r hr =>
      Complex.ofReal_ne_zero.2 (h.pos.trans_le hr.1).ne')
  have h1 := Complex.continuous_normSq.comp_continuousOn hD
  have h2 := Complex.continuous_normSq.comp_continuousOn hu
  simp only [Function.comp_def] at h1 h2
  fun_prop

/-- For a mode in the sense of `AxisymmetricSwirlMode` with growth rate `s`, the product of `s ^ 2`
and the integral of `r * (|u' + u / r| ^ 2 + k ^ 2 * |u| ^ 2)` over `[R₁, R₂]` equals `-k ^ 2`
times the integral of `r * (Φ * |u| ^ 2)`, where `Φ` is the Rayleigh discriminant and `u'` is the
derivative within `[R₁, R₂]`. -/
lemma sq_mul_integral_eq (h : AxisymmetricSwirlMode R₁ R₂ k Ω s u) :
    s ^ 2 * ((∫ r in R₁..R₂, r * (Complex.normSq (derivWithin u (Icc R₁ R₂) r + u r / (r : ℂ))
        + k ^ 2 * Complex.normSq (u r)) : ℝ) : ℂ)
      = ((-(k ^ 2 * ∫ r in R₁..R₂, r * (rayleighDiscriminant R₁ R₂ Ω r
          * Complex.normSq (u r))) : ℝ) : ℂ) := by
  have hQ := h.continuousOn_mul_normSq_add
  have hΦ := continuousOn_rayleighDiscriminant h.pos h.lt h.contDiffOn_Ω
  have hUD : UniqueDiffOn ℝ (Icc R₁ R₂) := uniqueDiffOn_Icc h.lt
  have hu : ContinuousOn u (Icc R₁ R₂) := h.contDiffOn_u.continuousOn
  have h1 : ContDiffOn ℝ 1 (derivWithin u (Icc R₁ R₂)) (Icc R₁ R₂) :=
    h.contDiffOn_u.derivWithin hUD (by norm_num)
  have du : ∀ r ∈ Icc R₁ R₂, HasDerivWithinAt u (derivWithin u (Icc R₁ R₂) r) (Icc R₁ R₂) r :=
    fun r hr => (h.contDiffOn_u.differentiableOn (by norm_num) r hr).hasDerivWithinAt
  have du' : ∀ r ∈ Icc R₁ R₂, HasDerivWithinAt (derivWithin u (Icc R₁ R₂))
      (iteratedDerivWithin 2 u (Icc R₁ R₂) r) (Icc R₁ R₂) r := fun r hr => by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (h1.differentiableOn (by norm_num) r hr).hasDerivWithinAt
  have hB : ContinuousOn (fun r => r * (rayleighDiscriminant R₁ R₂ Ω r * Complex.normSq (u r)))
      (Icc R₁ R₂) := by
    have h2 := Complex.continuous_normSq.comp_continuousOn hu
    simp only [Function.comp_def] at h2
    fun_prop
  have heq := h.equation
  set I := Icc R₁ R₂
  set u₁ := derivWithin u I
  set u₂ := iteratedDerivWithin 2 u I
  set Φ := rayleighDiscriminant R₁ R₂ Ω
  set Q : ℝ → ℝ := fun r => r * (Complex.normSq (u₁ r + u r / (r : ℂ))
    + k ^ 2 * Complex.normSq (u r))
  -- the integrand is the derivative of `s ^ 2 * (r * conj u * (u' + u / r))`
  have dH : ∀ r ∈ I, HasDerivWithinAt
      (fun r : ℝ => s ^ 2 * (((r : ℂ) * star (u r)) * (u₁ r + u r / (r : ℂ))))
      (s ^ 2 * (Q r : ℂ) + ((k ^ 2 * (r * (Φ r * Complex.normSq (u r))) : ℝ) : ℂ)) I r := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos.trans_le hr.1).ne'
    have dr : HasDerivWithinAt (fun r : ℝ => (r : ℂ)) 1 I r := by
      simpa using (hasDerivWithinAt_id r I).ofReal_comp
    have dc : HasDerivWithinAt (fun r => star (u r)) (star (u₁ r)) I r :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt r (du r hr)
    refine (((dr.fun_mul dc).fun_mul ((du' r hr).fun_add
      ((du r hr).fun_div dr hr0))).const_mul (s ^ 2)).congr_deriv ?_
    have h0 := heq r hr
    simp only [Q]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    simp only [← starRingEnd_apply, map_add, map_div₀, Complex.conj_ofReal]
    have h2 : s ^ 2 * (u₂ r + (u₁ r * r - u r * 1) / (r : ℂ) ^ 2)
        = (k : ℂ) ^ 2 * (Φ r : ℂ) * u r + s ^ 2 * ((k : ℂ) ^ 2 * u r) := by
      rw [← h0]
      field_simp
      ring
    linear_combination (norm := skip) ((r : ℂ) * (starRingEnd ℂ) (u r)) * h2
    field_simp
    ring
  have hint : ∫ r in R₁..R₂,
      (s ^ 2 * (Q r : ℂ) + ((k ^ 2 * (r * (Φ r * Complex.normSq (u r))) : ℝ) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.lt.le
      (fun r hr => (dH r hr).continuousWithinAt)
      (fun r hr => (dH r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))]
    · simp [h.left, h.right]
    · exact ContinuousOn.intervalIntegrable_of_Icc h.lt.le (by fun_prop)
  rw [intervalIntegral.integral_add
      (ContinuousOn.intervalIntegrable_of_Icc h.lt.le (by fun_prop))
      (ContinuousOn.intervalIntegrable_of_Icc h.lt.le (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul] at hint
  rw [Complex.ofReal_neg]
  exact eq_neg_of_add_eq_zero_left hint

/-- For a mode in the sense of `AxisymmetricSwirlMode` at the wavenumber `k`, the integral of
`r * (|u' + u / r| ^ 2 + k ^ 2 * |u| ^ 2)` over `[R₁, R₂]` is positive; the proof uses no hypothesis
`k ≠ 0`. The derivative `u'` is taken within `[R₁, R₂]`. -/
lemma integral_mul_normSq_pos (h : AxisymmetricSwirlMode R₁ R₂ k Ω s u) :
    0 < ∫ r in R₁..R₂, r * (Complex.normSq (derivWithin u (Icc R₁ R₂) r + u r / (r : ℂ))
      + k ^ 2 * Complex.normSq (u r)) := by
  have hnn : ∀ r, 0 ≤ k ^ 2 * Complex.normSq (u r) := fun r =>
    mul_nonneg (sq_nonneg k) (Complex.normSq_nonneg _)
  refine intervalIntegral.integral_pos h.lt h.continuousOn_mul_normSq_add
    (fun r hr => mul_nonneg (h.pos.trans hr.1).le
      (add_nonneg (Complex.normSq_nonneg _) (hnn r))) ?_
  by_contra! hcon
  -- otherwise `r * u` has zero derivative on `[R₁, R₂]`
  have dru : ∀ r ∈ Icc R₁ R₂, HasDerivWithinAt (fun r : ℝ => (r : ℂ) * u r) 0 (Icc R₁ R₂) r := by
    intro r hr
    have hr0 : 0 < r := h.pos.trans_le hr.1
    have dr : HasDerivWithinAt (fun r : ℝ => (r : ℂ)) 1 (Icc R₁ R₂) r := by
      simpa using (hasDerivWithinAt_id r (Icc R₁ R₂)).ofReal_comp
    refine (dr.fun_mul
      (h.contDiffOn_u.differentiableOn (by norm_num) r hr).hasDerivWithinAt).congr_deriv ?_
    have h1 := nonpos_of_mul_nonpos_right (hcon r hr) hr0
    have h2 : derivWithin u (Icc R₁ R₂) r + u r / (r : ℂ) = 0 := by
      rw [← Complex.normSq_eq_zero]
      exact le_antisymm (by linarith [hnn r]) (Complex.normSq_nonneg _)
    have h3 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    field_simp at h2
    linear_combination h2
  obtain ⟨r, hr, hur⟩ := h.exists_ne_zero
  have h1 := constant_of_derivWithin_zero (fun x hx => (dru x hx).differentiableWithinAt)
    (fun x hx => (dru x (Ico_subset_Icc_self hx)).derivWithin
      (uniqueDiffOn_Icc h.lt x (Ico_subset_Icc_self hx))) r hr
  rw [h.left, mul_zero] at h1
  exact hur ((mul_eq_zero.1 h1).resolve_left
    (Complex.ofReal_ne_zero.2 (h.pos.trans_le hr.1).ne'))

/-- A mode in the sense of `AxisymmetricSwirlMode` has a nonzero axial wavenumber. -/
lemma wavenumber_ne_zero (h : AxisymmetricSwirlMode R₁ R₂ k Ω s u) : k ≠ 0 := by
  intro hk
  have h1 := h.sq_mul_integral_eq
  have h2 := h.integral_mul_normSq_pos
  rw [show ((-(k ^ 2 * ∫ r in R₁..R₂, r * (rayleighDiscriminant R₁ R₂ Ω r
    * Complex.normSq (u r))) : ℝ) : ℂ) = 0 by simp [hk]] at h1
  exact (mul_ne_zero (pow_ne_zero 2 h.ne_zero) (Complex.ofReal_ne_zero.2 h2.ne')) h1

/-! ### C. The sufficient condition for stability -/

/-- For a mode in the sense of `AxisymmetricSwirlMode` with growth rate `s`, if the Rayleigh
discriminant is nonnegative on `[R₁, R₂]`, then `s ^ 2` is real and not positive. -/
lemma sq_im_eq_zero_and_sq_re_nonpos (h : AxisymmetricSwirlMode R₁ R₂ k Ω s u)
    (hΦ : ∀ r ∈ Icc R₁ R₂, 0 ≤ rayleighDiscriminant R₁ R₂ Ω r) :
    (s ^ 2).im = 0 ∧ (s ^ 2).re ≤ 0 := by
  have h1 := h.sq_mul_integral_eq
  have h2 := h.integral_mul_normSq_pos
  have h3 : 0 ≤ ∫ r in R₁..R₂, r * (rayleighDiscriminant R₁ R₂ Ω r * Complex.normSq (u r)) :=
    intervalIntegral.integral_nonneg h.lt.le fun r hr =>
      mul_nonneg (h.pos.trans_le hr.1).le (mul_nonneg (hΦ r hr) (Complex.normSq_nonneg _))
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  rw [Complex.re_mul_ofReal, Complex.ofReal_re] at hre
  rw [Complex.im_mul_ofReal, Complex.ofReal_im] at him
  refine ⟨(mul_eq_zero.1 him).resolve_right h2.ne', nonpos_of_mul_nonpos_left ?_ h2⟩
  rw [hre]
  exact neg_nonpos.2 (mul_nonneg (sq_nonneg k) h3)

/-- Consider an axisymmetric normal mode in the sense of `AxisymmetricSwirlMode`: a solution of the
boundary-value problem stated there, whose derivation from the linearised Euler equations is not
formalised, with nonzero growth rate `s`, for a swirling flow between the cylinders `r = R₁` and
`r = R₂`. If the Rayleigh discriminant
`Φ r = (d/dr) (r ^ 4 * Ω r ^ 2) / r ^ 3`, with the derivative taken within `[R₁, R₂]`, is
nonnegative on `[R₁, R₂]`, then `s.re = 0`: the mode neither grows nor decays exponentially. -/
theorem re_eq_zero (h : AxisymmetricSwirlMode R₁ R₂ k Ω s u)
    (hΦ : ∀ r ∈ Icc R₁ R₂, 0 ≤ rayleighDiscriminant R₁ R₂ Ω r) : s.re = 0 := by
  obtain ⟨him, hre⟩ := h.sq_im_eq_zero_and_sq_re_nonpos hΦ
  rw [sq, Complex.mul_im] at him
  rw [sq, Complex.mul_re] at hre
  by_contra h0
  have h1 : s.im = 0 := (mul_eq_zero.1 (by linarith : s.re * s.im = 0)).resolve_left h0
  rw [h1] at hre
  nlinarith [mul_self_pos.2 h0]

end AxisymmetricSwirlMode

end FluidDynamics.HydrodynamicStability
