/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PhyslibExt.EarthScience.DampedOscillator

/-!
# Absorbed power and half-power width of a driven damped oscillator

For `m x'' + mγx' + mω₀²x = F₀ cos(ωt)` with `m`, `ω₀`, `γ` positive and `F₀`
nonzero, the complex response `xhat ω = F₀ / (m * (ω₀² - ω² + iγω))` gives the
harmonic steady state `x(t) = Re(xhat e^{iωt})` at every positive driving
frequency. Its mean input power over a full period equals its mean dissipated
power and equals `P(ω) = F₀²/(2m) * γω²/((ω₀²-ω²)²+γ²ω²)`. The power has a unique
maximum on positive frequencies at `ω₀`, of value `F₀²/(2mγ)`; its positive
half-power frequencies are exactly `ωMinus = (√(γ²+4ω₀²)-γ)/2` and
`ωPlus = (√(γ²+4ω₀²)+γ)/2`, of difference `γ`, product `ω₀²` and relative full
width `1/Q` for `Q = ω₀/γ`. Time averages use Mathlib's interval average over
one period `2π/ω`.

## i. Overview

The real and imaginary parts of the complex response give the harmonic
coefficients `A` and `B`; the oscillator equation then follows from
`EarthScience.damped_oscillator_ode` with normalized forcing `F₀/m` and damping
parameter `γ/2`. Both power averages reduce to the period integrals of `cos²`,
`sin²` and `sin·cos`, computed from Mathlib's integrals of `cos`, `sin`, `cos²`
and `sin²` via a linear change of variable. The maximum, the half-power
frequencies and the width are field and square-root identities for the power
formula.

## ii. Key results

- `PhyslibExt.Physics.dampedOscillator_absorbedPower`: the steady-state
  oscillator equation, the mean-power formula, its unique maximum, the exact
  half-power frequencies, and the width identities.

## iii. Table of contents

- A. Harmonic derivatives
- B. Period integrals
- C. Complex response and oscillator equation
- D. Power formula, maximum, half-power frequencies and width

## iv. References

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
  Vol. I, New Millennium Edition (Basic Books, 2010), Sections 23-2, 23-4, 24-1
  and 24-2, online edition by the California Institute of Technology:
  https://www.feynmanlectures.caltech.edu/I_23.html and
  https://www.feynmanlectures.caltech.edu/I_24.html. Equations (23.8), (23.11)
  and (24.3)–(24.4) give the forced response and the mean-power formula; the
  exact half-power frequencies here follow by solving that formula.
-/

@[expose] public section

namespace PhyslibExt.Physics

open MeasureTheory intervalIntegral

/-! ## A. Harmonic derivatives -/

private theorem hasDerivAt_harmonic (A B ω t : ℝ) :
    HasDerivAt (fun u => A * Real.cos (ω * u) + B * Real.sin (ω * u))
      (-A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t)) t := by
  have hlin : HasDerivAt (fun u : ℝ => ω * u) ω t := by
    have h := (hasDerivAt_id' t).const_mul ω
    simpa using h
  have hcos : HasDerivAt (fun u => Real.cos (ω * u)) (-Real.sin (ω * t) * ω) t :=
    hlin.cos
  have hsin : HasDerivAt (fun u => Real.sin (ω * u)) (Real.cos (ω * t) * ω) t :=
    hlin.sin
  have h := (hcos.const_mul A).add (hsin.const_mul B)
  have hval : A * (-Real.sin (ω * t) * ω) + B * (Real.cos (ω * t) * ω)
      = -A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t) := by ring
  rwa [hval] at h

private theorem deriv_deriv_harmonic (A B ω t : ℝ) :
    deriv (deriv (fun u => A * Real.cos (ω * u) + B * Real.sin (ω * u))) t
      = -ω ^ 2 * (A * Real.cos (ω * t) + B * Real.sin (ω * t)) := by
  have e1 : deriv (fun u => A * Real.cos (ω * u) + B * Real.sin (ω * u))
      = fun u => (B * ω) * Real.cos (ω * u) + (-A * ω) * Real.sin (ω * u) := by
    funext u
    rw [(hasDerivAt_harmonic A B ω u).deriv]
    ring
  have h2 := (hasDerivAt_harmonic (B * ω) (-A * ω) ω t).deriv
  rw [e1, h2]
  ring

/-! ## B. Period integrals -/

private theorem continuous_cos_linear (c : ℝ) :
    Continuous (fun t : ℝ => Real.cos (c * t)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

private theorem continuous_sin_linear (c : ℝ) :
    Continuous (fun t : ℝ => Real.sin (c * t)) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

private theorem integral_cos_linear_eq_zero {c a T : ℝ} (hc : c ≠ 0)
    (hend : Real.sin (c * (a + T)) = Real.sin (c * a)) :
    ∫ t in a..(a + T), Real.cos (c * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.cos x) hc,
    integral_cos, hend, sub_self, smul_zero]

private theorem integral_sin_linear_eq_zero {c a T : ℝ} (hc : c ≠ 0)
    (hend : Real.cos (c * (a + T)) = Real.cos (c * a)) :
    ∫ t in a..(a + T), Real.sin (c * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x) hc,
    integral_sin, hend, sub_self, smul_zero]

private theorem endpoint_key {ω a T : ℝ} (hT : ω * T = 2 * Real.pi) :
    ω * (a + T) = ω * a + 2 * Real.pi := by
  rw [mul_add, hT]

private theorem endpoint_key2 {ω a T : ℝ} (hT : ω * T = 2 * Real.pi) :
    2 * ω * (a + T) = (2 * ω * a + 2 * Real.pi) + 2 * Real.pi := by
  linear_combination 2 * hT

private theorem sin_endpoint {ω a T : ℝ} (hT : ω * T = 2 * Real.pi) :
    Real.sin (ω * (a + T)) = Real.sin (ω * a) := by
  rw [endpoint_key hT, Real.sin_add_two_pi]

private theorem cos_endpoint {ω a T : ℝ} (hT : ω * T = 2 * Real.pi) :
    Real.cos (ω * (a + T)) = Real.cos (ω * a) := by
  rw [endpoint_key hT, Real.cos_add_two_pi]

private theorem sin_endpoint2 {ω a T : ℝ} (hT : ω * T = 2 * Real.pi) :
    Real.sin (2 * ω * (a + T)) = Real.sin (2 * ω * a) := by
  rw [endpoint_key2 hT, Real.sin_add_two_pi, Real.sin_add_two_pi]

private theorem cos_endpoint2 {ω a T : ℝ} (hT : ω * T = 2 * Real.pi) :
    Real.cos (2 * ω * (a + T)) = Real.cos (2 * ω * a) := by
  rw [endpoint_key2 hT, Real.cos_add_two_pi, Real.cos_add_two_pi]

private theorem integral_cos_omega {ω a T : ℝ} (hω : ω ≠ 0)
    (hT : ω * T = 2 * Real.pi) :
    ∫ t in a..(a + T), Real.cos (ω * t) = 0 :=
  integral_cos_linear_eq_zero (c := ω) hω (sin_endpoint hT)

private theorem integral_sin_omega {ω a T : ℝ} (hω : ω ≠ 0)
    (hT : ω * T = 2 * Real.pi) :
    ∫ t in a..(a + T), Real.sin (ω * t) = 0 :=
  integral_sin_linear_eq_zero (c := ω) hω (cos_endpoint hT)

private theorem integral_cos_2omega {ω a T : ℝ} (hω : ω ≠ 0)
    (hT : ω * T = 2 * Real.pi) :
    ∫ t in a..(a + T), Real.cos (2 * ω * t) = 0 := by
  have hc : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
  exact integral_cos_linear_eq_zero (c := 2 * ω) hc (sin_endpoint2 hT)

private theorem integral_sin_2omega {ω a T : ℝ} (hω : ω ≠ 0)
    (hT : ω * T = 2 * Real.pi) :
    ∫ t in a..(a + T), Real.sin (2 * ω * t) = 0 := by
  have hc : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
  exact integral_sin_linear_eq_zero (c := 2 * ω) hc (cos_endpoint2 hT)

private theorem integral_cos_sq_period {ω a T : ℝ} (hω : ω ≠ 0)
    (hT : ω * T = 2 * Real.pi) :
    ∫ t in a..(a + T), Real.cos (ω * t) ^ 2 = T / 2 := by
  have hsin : Real.sin (ω * (a + T)) = Real.sin (ω * a) := sin_endpoint hT
  have hcos : Real.cos (ω * (a + T)) = Real.cos (ω * a) := cos_endpoint hT
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.cos x ^ 2) hω,
    integral_cos_sq, hcos, hsin, smul_eq_mul]
  have htrig : Real.cos (ω * a) * Real.sin (ω * a) -
      Real.cos (ω * a) * Real.sin (ω * a) = 0 := sub_self _
  rw [htrig, zero_add]
  have hωT : ω * (a + T) - ω * a = ω * T := by ring
  rw [hωT]
  field_simp

private theorem integral_sin_sq_period {ω a T : ℝ} (hω : ω ≠ 0)
    (hT : ω * T = 2 * Real.pi) :
    ∫ t in a..(a + T), Real.sin (ω * t) ^ 2 = T / 2 := by
  have hsin : Real.sin (ω * (a + T)) = Real.sin (ω * a) := sin_endpoint hT
  have hcos : Real.cos (ω * (a + T)) = Real.cos (ω * a) := cos_endpoint hT
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x ^ 2) hω,
    integral_sin_sq, hsin, hcos, smul_eq_mul]
  have htrig : Real.sin (ω * a) * Real.cos (ω * a) -
      Real.sin (ω * a) * Real.cos (ω * a) = 0 := sub_self _
  rw [htrig, zero_add]
  have hωT : ω * (a + T) - ω * a = ω * T := by ring
  rw [hωT]
  field_simp

private theorem integral_sin_mul_cos_period {ω a T : ℝ} (hω : ω ≠ 0)
    (hT : ω * T = 2 * Real.pi) :
    ∫ t in a..(a + T), Real.sin (ω * t) * Real.cos (ω * t) = 0 := by
  have heq : (fun t => Real.sin (ω * t) * Real.cos (ω * t))
      = (fun t => Real.sin (2 * ω * t) / 2) := by
    funext t
    have h := Real.sin_two_mul (ω * t)
    have harg : 2 * (ω * t) = 2 * ω * t := by ring
    rw [harg] at h
    rw [h]
    ring
  rw [heq, intervalIntegral.integral_div, integral_sin_2omega hω hT, zero_div]

/-! ## C. Complex response and oscillator equation -/

private theorem resp_z_eq {ω₀ γ ω : ℝ} :
    ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 + Complex.I * (γ : ℂ) * (ω : ℂ))
      = ((ω₀ ^ 2 - ω ^ 2 : ℝ) : ℂ) + ((γ * ω : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

private theorem resp_w_re {m ω₀ γ ω : ℝ} :
    ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 + Complex.I * (γ : ℂ) * (ω : ℂ))).re
      = m * (ω₀ ^ 2 - ω ^ 2) := by
  rw [resp_z_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, sub_self]

private theorem resp_w_im {m ω₀ γ ω : ℝ} :
    ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 + Complex.I * (γ : ℂ) * (ω : ℂ))).im
      = m * (γ * ω) := by
  rw [resp_z_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_self]

private theorem xhat_re {F₀ m ω₀ γ ω : ℝ} (hm : m ≠ 0)
    (hD : (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2 ≠ 0) :
    ((F₀ : ℂ) / ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 +
      Complex.I * (γ : ℂ) * (ω : ℂ)))).re
      = (F₀ / m) * (ω₀ ^ 2 - ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) := by
  have hb : (2 : ℝ) * (γ / 2) * ω = γ * ω := by ring
  have hD' : (ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2 ≠ 0 := by
    rw [← hb]
    exact hD
  rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply,
    resp_w_re, resp_w_im]
  have hnorm : (m * (ω₀ ^ 2 - ω ^ 2)) * (m * (ω₀ ^ 2 - ω ^ 2)) +
      (m * (γ * ω)) * (m * (γ * ω))
      = m ^ 2 * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2) := by ring
  rw [hnorm, hb]
  have hY : m ^ 2 * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hm) hD'
  field_simp
  ring

private theorem xhat_im {F₀ m ω₀ γ ω : ℝ} (hm : m ≠ 0)
    (hD : (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2 ≠ 0) :
    ((F₀ : ℂ) / ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 +
      Complex.I * (γ : ℂ) * (ω : ℂ)))).im
      = -((F₀ / m) * (2 * (γ / 2) * ω) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2)) := by
  have hb : (2 : ℝ) * (γ / 2) * ω = γ * ω := by ring
  have hD' : (ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2 ≠ 0 := by
    rw [← hb]
    exact hD
  rw [Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply,
    resp_w_re, resp_w_im]
  have hnorm : (m * (ω₀ ^ 2 - ω ^ 2)) * (m * (ω₀ ^ 2 - ω ^ 2)) +
      (m * (γ * ω)) * (m * (γ * ω))
      = m ^ 2 * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2) := by ring
  rw [hnorm, hb]
  have hY : m ^ 2 * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hm) hD'
  field_simp
  ring

private theorem exp_arg_eq {ω t : ℝ} :
    Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

private theorem exp_factor_re {ω t : ℝ} :
    (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re = Real.cos (ω * t) := by
  rw [exp_arg_eq]
  exact Complex.exp_ofReal_mul_I_re _

private theorem exp_factor_im {ω t : ℝ} :
    (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).im = Real.sin (ω * t) := by
  rw [exp_arg_eq]
  exact Complex.exp_ofReal_mul_I_im _

private theorem x_eq_harmonic {F₀ m ω₀ γ ω t : ℝ} (hm : m ≠ 0)
    (hD : (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2 ≠ 0) :
    (((F₀ : ℂ) / ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 +
      Complex.I * (γ : ℂ) * (ω : ℂ))) *
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))).re
      = (F₀ / m) * (ω₀ ^ 2 - ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) *
        Real.cos (ω * t) +
      (F₀ / m) * (2 * (γ / 2) * ω) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) *
        Real.sin (ω * t) := by
  rw [Complex.mul_re, exp_factor_re, exp_factor_im, xhat_re hm hD, xhat_im hm hD]
  ring

private theorem denom_ne_zero {ω₀ γ ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) :
    (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2 ≠ 0 := by
  have hb : (2 : ℝ) * (γ / 2) * ω = γ * ω := by ring
  rw [hb]
  have hpos : 0 < (ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (mul_pos hγ hω) 2)
  exact ne_of_gt hpos

private theorem ode_holds {F₀ m ω₀ γ ω : ℝ} (x : ℝ → ℝ)
    (hm : 0 < m) (hγ : 0 < γ) (hω : 0 < ω)
    (hx : ∀ t, x t = (F₀ / m) * (ω₀ ^ 2 - ω ^ 2) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) * Real.cos (ω * t) +
      (F₀ / m) * (2 * (γ / 2) * ω) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) * Real.sin (ω * t)) :
    ∀ t, m * deriv (deriv x) t + m * γ * deriv x t + m * ω₀ ^ 2 * x t =
      F₀ * Real.cos (ω * t) := by
  have hD := denom_ne_zero (ω₀ := ω₀) hγ hω
  have xfun : x = fun u => (F₀ / m) * (ω₀ ^ 2 - ω ^ 2) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) * Real.cos (ω * u) +
      (F₀ / m) * (2 * (γ / 2) * ω) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) * Real.sin (ω * u) :=
    funext hx
  intro t
  have hx' : deriv x t = -((F₀ / m) * (ω₀ ^ 2 - ω ^ 2) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2)) * ω * Real.sin (ω * t) +
      ((F₀ / m) * (2 * (γ / 2) * ω) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2)) * ω * Real.cos (ω * t) := by
    rw [xfun]
    exact (hasDerivAt_harmonic _ _ _ _).deriv
  have hx'' : deriv (deriv x) t = -ω ^ 2 * x t := by
    conv_lhs => rw [xfun]
    rw [deriv_deriv_harmonic, hx t]
  have hode := EarthScience.damped_oscillator_ode (F := F₀ / m) (γ := γ / 2)
    (ω₀ := ω₀) (ω := ω) x t hD (hx t) hx' hx''
  have hgoal : m * deriv (deriv x) t + m * γ * deriv x t + m * ω₀ ^ 2 * x t
      = m * (deriv (deriv x) t + 2 * (γ / 2) * deriv x t + ω₀ ^ 2 * x t) := by
    ring
  have hF : m * ((F₀ / m) * Real.cos (ω * t)) = F₀ * Real.cos (ω * t) := by
    have hmne : m ≠ 0 := ne_of_gt hm
    field_simp
  rw [hgoal, hode, hF]

/-! ## D. Power formula, maximum, half-power frequencies and width -/

private theorem power_input_integral {F₀ ω a T : ℝ} (x : ℝ → ℝ) {A B : ℝ}
    (hω : ω ≠ 0) (hT : ω * T = 2 * Real.pi)
    (hx : ∀ t, x t = A * Real.cos (ω * t) + B * Real.sin (ω * t)) :
    ∫ t in a..(a + T), F₀ * Real.cos (ω * t) * deriv x t
      = F₀ * B * ω * T / 2 := by
  have xfun : x = fun u => A * Real.cos (ω * u) + B * Real.sin (ω * u) :=
    funext hx
  have dpt : ∀ t, deriv x t = -A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t) := by
    intro t
    rw [xfun]
    exact (hasDerivAt_harmonic _ _ _ _).deriv
  have heq : (fun t => F₀ * Real.cos (ω * t) * deriv x t)
      = (fun t => (-F₀ * A * ω) * (Real.sin (ω * t) * Real.cos (ω * t)) +
        (F₀ * B * ω) * (Real.cos (ω * t) ^ 2)) := by
    funext t
    rw [dpt t]
    ring
  have hint1 : IntervalIntegrable
      (fun t => (-F₀ * A * ω) * (Real.sin (ω * t) * Real.cos (ω * t)))
      volume a (a + T) :=
    (continuous_const.mul
      ((continuous_sin_linear ω).mul (continuous_cos_linear ω))).intervalIntegrable
      a (a + T)
  have hint2 : IntervalIntegrable
      (fun t => (F₀ * B * ω) * (Real.cos (ω * t) ^ 2)) volume a (a + T) :=
    (continuous_const.mul
      ((continuous_cos_linear ω).pow 2)).intervalIntegrable a (a + T)
  rw [heq, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_mul_cos_period hω hT, integral_cos_sq_period hω hT]
  ring

private theorem power_diss_integral {ω a T : ℝ} (x : ℝ → ℝ) {A B : ℝ}
    (hω : ω ≠ 0) (hT : ω * T = 2 * Real.pi)
    (hx : ∀ t, x t = A * Real.cos (ω * t) + B * Real.sin (ω * t)) :
    ∫ t in a..(a + T), (deriv x t) ^ 2 = (A ^ 2 + B ^ 2) * ω ^ 2 * T / 2 := by
  have xfun : x = fun u => A * Real.cos (ω * u) + B * Real.sin (ω * u) :=
    funext hx
  have dpt : ∀ t, deriv x t = -A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t) := by
    intro t
    rw [xfun]
    exact (hasDerivAt_harmonic _ _ _ _).deriv
  have heq : (fun t => (deriv x t) ^ 2)
      = (fun t => ((A ^ 2 * ω ^ 2) * (Real.sin (ω * t) ^ 2) +
          (B ^ 2 * ω ^ 2) * (Real.cos (ω * t) ^ 2)) +
        ((-2 * A * B * ω ^ 2) * (Real.sin (ω * t) * Real.cos (ω * t)))) := by
    funext t
    rw [dpt t]
    ring
  have hintS : IntervalIntegrable
      (fun t => (A ^ 2 * ω ^ 2) * (Real.sin (ω * t) ^ 2) +
        (B ^ 2 * ω ^ 2) * (Real.cos (ω * t) ^ 2)) volume a (a + T) :=
    ((continuous_const.mul ((continuous_sin_linear ω).pow 2)).add
      (continuous_const.mul ((continuous_cos_linear ω).pow 2))).intervalIntegrable
      a (a + T)
  have hint1 : IntervalIntegrable
      (fun t => (A ^ 2 * ω ^ 2) * (Real.sin (ω * t) ^ 2)) volume a (a + T) :=
    (continuous_const.mul
      ((continuous_sin_linear ω).pow 2)).intervalIntegrable a (a + T)
  have hint2 : IntervalIntegrable
      (fun t => (B ^ 2 * ω ^ 2) * (Real.cos (ω * t) ^ 2)) volume a (a + T) :=
    (continuous_const.mul
      ((continuous_cos_linear ω).pow 2)).intervalIntegrable a (a + T)
  have hint3 : IntervalIntegrable
      (fun t => (-2 * A * B * ω ^ 2) * (Real.sin (ω * t) * Real.cos (ω * t)))
      volume a (a + T) :=
    (continuous_const.mul
      ((continuous_sin_linear ω).mul (continuous_cos_linear ω))).intervalIntegrable
      a (a + T)
  rw [heq, intervalIntegral.integral_add hintS hint3,
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_sq_period hω hT, integral_cos_sq_period hω hT,
    integral_sin_mul_cos_period hω hT]
  ring

private theorem partA {m ω₀ γ F₀ ω : ℝ} (x : ℝ → ℝ)
    (hm : 0 < m) (hγ : 0 < γ) (hω : 0 < ω)
    (hx : ∀ t, x t = (F₀ / m) * (ω₀ ^ 2 - ω ^ 2) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) * Real.cos (ω * t) +
      (F₀ / m) * (2 * (γ / 2) * ω) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) * Real.sin (ω * t)) :
    (∀ t : ℝ, m * deriv (deriv x) t + m * γ * deriv x t + m * ω₀ ^ 2 * x t =
      F₀ * Real.cos (ω * t)) ∧
    (∀ a : ℝ,
      (⨍ t in a..(a + 2 * Real.pi / ω), F₀ * Real.cos (ω * t) * deriv x t) =
        m * γ * (⨍ t in a..(a + 2 * Real.pi / ω), (deriv x t) ^ 2) ∧
      m * γ * (⨍ t in a..(a + 2 * Real.pi / ω), (deriv x t) ^ 2) =
        F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) /
          ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2)) := by
  have hD := denom_ne_zero (ω₀ := ω₀) hγ hω
  have hωne : ω ≠ 0 := ne_of_gt hω
  have hmne : m ≠ 0 := ne_of_gt hm
  have hT : ω * (2 * Real.pi / ω) = 2 * Real.pi := by
    rw [mul_comm, div_mul_cancel₀ _ hωne]
  have hTne : (2 * Real.pi / ω) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hωne
  have hb : (2 : ℝ) * (γ / 2) * ω = γ * ω := by ring
  have hD' : (ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2 ≠ 0 := by
    rw [← hb]
    exact hD
  have hD'' : (ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2
      = (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2 := by ring
  have hPne : (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2 ≠ 0 := by
    rw [← hD'']
    exact hD'
  have hDpos : 0 < (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2 :=
    lt_of_le_of_ne' (by positivity) hD
  have hamplitude := EarthScience.damped_oscillator_amplitude (F := F₀ / m)
    (γ := γ / 2) (ω₀ := ω₀) (ω := ω) hDpos
  have hAB : ((F₀ / m) * (ω₀ ^ 2 - ω ^ 2) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2)) ^ 2 +
      ((F₀ / m) * (2 * (γ / 2) * ω) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2)) ^ 2 =
      (F₀ / m) ^ 2 / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) := by
    have hsq := congrArg (fun x : ℝ => x ^ 2) hamplitude
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hsq
    have hrhs : (|F₀ / m| / Real.sqrt ((ω₀ ^ 2 - ω ^ 2) ^ 2 +
        (2 * (γ / 2) * ω) ^ 2)) ^ 2 =
        (F₀ / m) ^ 2 / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) := by
      rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt hDpos)]
    rw [hrhs] at hsq
    exact hsq
  have key : F₀ * ((F₀ / m) * (2 * (γ / 2) * ω) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2)) * ω * (2 * Real.pi / ω) / 2 =
      m * γ * (((((F₀ / m) * (ω₀ ^ 2 - ω ^ 2) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2)) ^ 2 +
      ((F₀ / m) * (2 * (γ / 2) * ω) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2)) ^ 2) * ω ^ 2 *
        (2 * Real.pi / ω) / 2)) := by
    rw [hAB, hb]
    field_simp
  have core : m * γ * ((((((F₀ / m) * (ω₀ ^ 2 - ω ^ 2) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2)) ^ 2 +
      ((F₀ / m) * (2 * (γ / 2) * ω) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2)) ^ 2) * ω ^ 2 *
        (2 * Real.pi / ω) / 2)) / (2 * Real.pi / ω)) =
      F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) := by
    rw [hAB, hb, hD'']
    field_simp
  refine ⟨ode_holds x hm hγ hω hx, fun a => ⟨?_, ?_⟩⟩
  · have I1 := power_input_integral (F₀ := F₀) (a := a) (T := 2 * Real.pi / ω) x
      hωne hT hx
    have I2 := power_diss_integral (a := a) (T := 2 * Real.pi / ω) x hωne hT hx
    have hda : a + 2 * Real.pi / ω - a = 2 * Real.pi / ω := by ring
    simp only [interval_average_eq_div, hda, I1, I2, key]
    ring
  · have I2 := power_diss_integral (a := a) (T := 2 * Real.pi / ω) x hωne hT hx
    have hda : a + 2 * Real.pi / ω - a = 2 * Real.pi / ω := by ring
    simp only [interval_average_eq_div, hda, I2, core]

private theorem partB {F₀ m ω₀ γ : ℝ} (hm : 0 < m) (hω₀ : 0 < ω₀) (hγ : 0 < γ) :
    F₀ ^ 2 / (2 * m) * (γ * ω₀ ^ 2) / ((ω₀ ^ 2 - ω₀ ^ 2) ^ 2 + γ ^ 2 * ω₀ ^ 2) =
      F₀ ^ 2 / (2 * m * γ) := by
  have hmne : m ≠ 0 := ne_of_gt hm
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hω₀ne : ω₀ ≠ 0 := ne_of_gt hω₀
  have h1 : (ω₀ ^ 2 - ω₀ ^ 2) ^ 2 + γ ^ 2 * ω₀ ^ 2 = γ ^ 2 * ω₀ ^ 2 := by ring
  rw [h1]
  have h2 : γ ^ 2 * ω₀ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hγne) (pow_ne_zero 2 hω₀ne)
  have h3 : 2 * m * γ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hmne) hγne
  field_simp

private theorem partC {F₀ m ω₀ γ ω : ℝ} (hm : 0 < m) (hω₀ : 0 < ω₀) (hγ : 0 < γ)
    (hF₀ : F₀ ≠ 0) (hω : 0 < ω) :
    F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) ≤
        F₀ ^ 2 / (2 * m) * (γ * ω₀ ^ 2) /
          ((ω₀ ^ 2 - ω₀ ^ 2) ^ 2 + γ ^ 2 * ω₀ ^ 2) ∧
      (F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) =
        F₀ ^ 2 / (2 * m) * (γ * ω₀ ^ 2) /
          ((ω₀ ^ 2 - ω₀ ^ 2) ^ 2 + γ ^ 2 * ω₀ ^ 2) ↔ ω = ω₀) := by
  have hPB := partB (F₀ := F₀) hm hω₀ hγ
  rw [hPB]
  have hK : 0 < F₀ ^ 2 / (2 * m) :=
    div_pos (sq_pos_of_ne_zero hF₀) (mul_pos two_pos hm)
  have hDω : 0 < (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (pow_pos hγ 2) (pow_pos hω 2))
  have hKγ : F₀ ^ 2 / (2 * m * γ) = (F₀ ^ 2 / (2 * m)) / γ := by ring
  have h1 : (F₀ ^ 2 / (2 * m) * (γ * ω ^ 2)) * γ =
      (F₀ ^ 2 / (2 * m)) * ((γ * ω ^ 2) * γ) := by ring
  have h2 : (γ * ω ^ 2) * γ = γ ^ 2 * ω ^ 2 := by ring
  rw [hKγ]
  constructor
  · rw [div_le_iff₀ hDω]
    have hmul : (F₀ ^ 2 / (2 * m) / γ) * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) =
        (F₀ ^ 2 / (2 * m)) * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) / γ := by
      ring
    rw [hmul, le_div_iff₀ hγ, h1]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hK)
    rw [h2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [div_eq_div_iff hDω.ne' hγ.ne', h1]
    have hcancel : ((F₀ ^ 2 / (2 * m)) * ((γ * ω ^ 2) * γ) =
        (F₀ ^ 2 / (2 * m)) * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2)) ↔
        ((γ * ω ^ 2) * γ = (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) :=
      ⟨mul_left_cancel₀ hK.ne', fun h => by rw [h]⟩
    rw [hcancel, h2]
    have hsq0 : (γ ^ 2 * ω ^ 2 = (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) ↔
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 = 0) := by
      constructor
      · intro h
        linarith
      · intro h
        rw [h, zero_add]
    rw [hsq0]
    constructor
    · intro h
      have h2a : ω₀ ^ 2 - ω ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp h
      have h3 : ω₀ ^ 2 = ω ^ 2 := sub_eq_zero.mp h2a
      have h5 := congrArg Real.sqrt h3.symm
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos hω,
        abs_of_pos hω₀] at h5
    · intro h
      rw [h, sub_self]
      exact zero_pow two_ne_zero

private theorem partD1 {ω₀ γ : ℝ} (hω₀ : 0 < ω₀) (hγ : 0 < γ) :
    0 < (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2 := by
  have h4 : 0 < 4 * ω₀ ^ 2 := mul_pos (by positivity) (pow_pos hω₀ 2)
  have h1 : γ ^ 2 < γ ^ 2 + 4 * ω₀ ^ 2 := by linarith
  have h2 : Real.sqrt (γ ^ 2) < Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg γ) h1
  rw [Real.sqrt_sq (le_of_lt hγ)] at h2
  exact div_pos (sub_pos.mpr h2) two_pos

private theorem partD2 {ω₀ γ : ℝ} (hγ : 0 < γ) :
    (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2 <
      (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2 := by
  linarith

private theorem partF {ω₀ γ : ℝ} :
    (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2 -
        (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2 = γ := by
  ring

private theorem partG {ω₀ γ : ℝ} :
    ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2) *
        ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2) = ω₀ ^ 2 := by
  have hS2 : (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2)) ^ 2 = γ ^ 2 + 4 * ω₀ ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination hS2 / 4

private theorem partH {ω₀ γ : ℝ} (hω₀ : 0 < ω₀) (hγ : 0 < γ) :
    (((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2) -
        ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2)) / ω₀
      = 1 / (ω₀ / γ) := by
  have hF := partF (ω₀ := ω₀) (γ := γ)
  rw [hF]
  have hω₀ne : ω₀ ≠ 0 := ne_of_gt hω₀
  have hγne : γ ≠ 0 := ne_of_gt hγ
  field_simp

private theorem partE {F₀ m ω₀ γ ω : ℝ} (hm : 0 < m) (hω₀ : 0 < ω₀) (hγ : 0 < γ)
    (hF₀ : F₀ ≠ 0) (hω : 0 < ω) :
    (F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) =
        (F₀ ^ 2 / (2 * m) * (γ * ω₀ ^ 2) /
          ((ω₀ ^ 2 - ω₀ ^ 2) ^ 2 + γ ^ 2 * ω₀ ^ 2)) / 2 ↔
      ω = (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2 ∨
        ω = (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2) := by
  have hPB := partB (F₀ := F₀) hm hω₀ hγ
  rw [hPB]
  have hK : 0 < F₀ ^ 2 / (2 * m) :=
    div_pos (sq_pos_of_ne_zero hF₀) (mul_pos two_pos hm)
  have hDω : 0 < (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (pow_pos hγ 2) (pow_pos hω 2))
  have hK2 : (F₀ ^ 2 / (2 * m * γ)) / 2 = (F₀ ^ 2 / (2 * m)) / (2 * γ) := by ring
  rw [hK2, div_eq_div_iff hDω.ne' (mul_ne_zero two_ne_zero hγ.ne')]
  have h1 : (F₀ ^ 2 / (2 * m) * (γ * ω ^ 2)) * (2 * γ) =
      (F₀ ^ 2 / (2 * m)) * ((γ * ω ^ 2) * (2 * γ)) := by ring
  rw [h1]
  have hcancel : ((F₀ ^ 2 / (2 * m)) * ((γ * ω ^ 2) * (2 * γ)) =
      (F₀ ^ 2 / (2 * m)) * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2)) ↔
      ((γ * ω ^ 2) * (2 * γ) = (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) :=
    ⟨mul_left_cancel₀ hK.ne', fun h => by rw [h]⟩
  rw [hcancel]
  have hquad : ((γ * ω ^ 2) * (2 * γ) = (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) ↔
      ((ω ^ 2) ^ 2 - (2 * ω₀ ^ 2 + γ ^ 2) * ω ^ 2 + ω₀ ^ 2 ^ 2 = 0) := by
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h
  rw [hquad]
  have hS2 : (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2)) ^ 2 = γ ^ 2 + 4 * ω₀ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hrsum : ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2) ^ 2 +
        ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2) ^ 2
      = 2 * ω₀ ^ 2 + γ ^ 2 := by
    have h : (((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2) ^ 2 +
        ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2) ^ 2)
        = ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2)) ^ 2 + γ ^ 2) / 2 := by ring
    rw [h, hS2]
    ring
  have hrprod : (((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2) ^ 2) *
        (((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2) ^ 2)
      = (ω₀ ^ 2) ^ 2 := by
    have h : (((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2) ^ 2) *
        (((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2) ^ 2)
        = (((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2)) ^ 2 - γ ^ 2) / 4) ^ 2 := by ring
    rw [h, hS2]
    ring
  have hfact : (ω ^ 2) ^ 2 - (2 * ω₀ ^ 2 + γ ^ 2) * ω ^ 2 + ω₀ ^ 2 ^ 2
      = (ω ^ 2 - ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2) ^ 2) *
        (ω ^ 2 - ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2) ^ 2) := by
    linear_combination (ω ^ 2) * hrsum - hrprod
  rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hM := partD1 hω₀ hγ
  have hP : 0 < (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2 :=
    div_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hγ) two_pos
  constructor
  · rintro (h | h)
    · left
      have h5 := congrArg Real.sqrt h
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos hω,
        abs_of_pos hM] at h5
    · right
      have h5 := congrArg Real.sqrt h
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos hω,
        abs_of_pos hP] at h5
  · rintro (h | h)
    · left
      rw [h]
    · right
      rw [h]

/-- For positive mass `m`, natural frequency `ω₀`, and damping rate `γ`, and nonzero real
forcing amplitude `F₀`, the complex response
`xhat ω = F₀ / (m * (ω₀² - ω² + iγω))` gives the steady-state solution of
`m x'' + mγ x' + mω₀² x = F₀ cos(ωt)` at every positive driving frequency.
Its mean input power over any full period equals its mean dissipated power and equals
`P ω = F₀² / (2m) * γω² / ((ω₀² - ω²)² + γ²ω²)`.

The power has a unique maximum on positive frequencies at `ω₀`, of value `F₀² / (2mγ)`.
Its positive half-power frequencies are exactly
`ωMinus = (√(γ² + 4ω₀²) - γ) / 2` and `ωPlus = (√(γ² + 4ω₀²) + γ) / 2`.
Their difference is `γ`, their product is `ω₀²`, and their relative full width is `1 / Q`
for `Q = ω₀ / γ`.

The displacement-amplitude prerequisite `EarthScience.damped_oscillator_amplitude` uses
the normalized forcing `F = F₀ / m` and damping parameter `γ / 2` for this convention.
Time averages here use Mathlib's interval average over one period `2π / ω`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 23-2, 23-4, 24-1 and 24-2,
online edition by the California Institute of Technology:
https://www.feynmanlectures.caltech.edu/I_23.html and
https://www.feynmanlectures.caltech.edu/I_24.html. Equations (23.8), (23.11) and (24.3)–(24.4)
give the forced response and the mean-power formula; the exact half-power frequencies here
follow by solving that formula. -/
public theorem dampedOscillator_absorbedPower (m ω₀ γ F₀ : ℝ)
    (hm : 0 < m) (hω₀ : 0 < ω₀) (hγ : 0 < γ) (hF₀ : F₀ ≠ 0) :
    let xhat : ℝ → ℂ := fun ω =>
      (F₀ : ℂ) / ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 +
        Complex.I * (γ : ℂ) * (ω : ℂ)))
    let x : ℝ → ℝ → ℝ := fun ω t =>
      (xhat ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re
    let P : ℝ → ℝ := fun ω =>
      F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2)
    let ωMinus := (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2
    let ωPlus := (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2
    let Q := ω₀ / γ
    (∀ ω : ℝ, 0 < ω →
      (∀ t : ℝ, m * deriv (deriv (x ω)) t + m * γ * deriv (x ω) t +
        m * ω₀ ^ 2 * x ω t = F₀ * Real.cos (ω * t)) ∧
      (∀ a : ℝ,
        (⨍ t in a..(a + 2 * Real.pi / ω), F₀ * Real.cos (ω * t) * deriv (x ω) t) =
          m * γ * (⨍ t in a..(a + 2 * Real.pi / ω), (deriv (x ω) t) ^ 2) ∧
        m * γ * (⨍ t in a..(a + 2 * Real.pi / ω), (deriv (x ω) t) ^ 2) = P ω)) ∧
    P ω₀ = F₀ ^ 2 / (2 * m * γ) ∧
    (∀ ω : ℝ, 0 < ω → P ω ≤ P ω₀ ∧ (P ω = P ω₀ ↔ ω = ω₀)) ∧
    0 < ωMinus ∧ ωMinus < ωPlus ∧
    (∀ ω : ℝ, 0 < ω → (P ω = P ω₀ / 2 ↔ ω = ωMinus ∨ ω = ωPlus)) ∧
    ωPlus - ωMinus = γ ∧
    ωPlus * ωMinus = ω₀ ^ 2 ∧
    (ωPlus - ωMinus) / ω₀ = 1 / Q := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω hω
    refine partA _ hm hγ hω ?_
    intro t
    exact x_eq_harmonic (ne_of_gt hm) (denom_ne_zero hγ hω)
  · exact partB hm hω₀ hγ
  · intro ω hω
    exact partC hm hω₀ hγ hF₀ hω
  · exact partD1 hω₀ hγ
  · exact partD2 hγ
  · intro ω hω
    exact partE hm hω₀ hγ hF₀ hω
  · exact partF
  · exact partG
  · exact partH hω₀ hγ

end PhyslibExt.Physics
