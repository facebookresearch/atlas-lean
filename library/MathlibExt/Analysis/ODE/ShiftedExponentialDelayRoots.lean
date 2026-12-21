/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Characteristic roots of the shifted-exponential delay equation

The linear delay equation with a shifted exponential delay kernel,
`η'(t) = -γ ∫ δ e^{-δ (τ - d)} 𝟙_{τ ≥ d} η(t - τ) dτ`, has the characteristic equation
`z + γ δ e^{-z d} / (δ + z) = 0`; multiplied by `δ + z` it reads

  `z ^ 2 + δ z + γ δ e^{-z d} = 0`.

For `d = 0` (a plain exponential kernel) this is the quadratic `z ^ 2 + δ z + γ δ = 0`.
This file studies the roots of `z ^ 2 + δ z + γ δ e^{-z d}` for `γ, δ > 0` and `d ≥ 0`. With the
critical frequency and the critical delay

  `ω⋆ = √((-δ ^ 2 + √(δ ^ 4 + 4 γ ^ 2 δ ^ 2)) / 2)`,  `d⋆ = arcsin (ω⋆ / γ) / ω⋆`,

every root has negative real part when `0 ≤ d < d⋆`, and `± i ω⋆` are roots when `d = d⋆`.
The critical delay is strictly increasing in `δ`, tends to `1 / γ` as `δ → 0⁺` and to
`π / (2 γ)` as `δ → ∞`.

## Main definitions

* `charFun γ δ d z = z ^ 2 + δ z + γ δ e^{-z d}`.
* `criticalFrequency γ δ = ω⋆` and `criticalDelay γ δ = d⋆`.

## Main results

* `charFun_eq_zero_iff`: the real and imaginary parts of `charFun γ δ d z = 0`.
* `criticalFrequency_sq_mul`: `ω⋆ ^ 2 (ω⋆ ^ 2 + δ ^ 2) = γ ^ 2 δ ^ 2`.
* `criticalDelay_eq_arctan`: `d⋆ = arctan (δ / ω⋆) / ω⋆` for `γ, δ > 0`.
* `re_neg_of_charFun_eq_zero`: for `γ, δ > 0` and `0 ≤ d < d⋆`, all roots lie in the open
  left half-plane.
* `charFun_criticalDelay_I_mul`, `charFun_criticalDelay_neg_I_mul`: for `γ, δ > 0`, `± i ω⋆`
  are roots at `d = d⋆`.
* `criticalDelay_strictMonoOn`: for `γ > 0`, `d⋆` is strictly increasing in `δ > 0`.
* `tendsto_criticalDelay_zero`, `tendsto_criticalDelay_atTop`: for `γ > 0`, the limits `1 / γ`
  as `δ → 0⁺` and `π / (2 γ)` as `δ → ∞`.

## References

* F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a controlled
  pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollaries 2 and 3, and
  Appendix G, Eqs. (26)–(29).
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace MetaMathlibExt.ShiftedExponentialDelay

/-- **Shifted-exponential characteristic function.** For rates `γ, δ` and shift `d`,
`charFun γ δ d z = z ^ 2 + δ z + γ δ e^{-z d}`, the numerator of `z + γ δ e^{-z d} / (z + δ)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
Eq. (27). -/
noncomputable def charFun (γ δ d : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + δ * z + γ * δ * Complex.exp (-(z * d))

/-- **Critical frequency.** `ω⋆ = √((-δ ^ 2 + √(δ ^ 4 + 4 γ ^ 2 δ ^ 2)) / 2)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
display after Eq. (29). -/
noncomputable def criticalFrequency (γ δ : ℝ) : ℝ :=
  √((-δ ^ 2 + √(δ ^ 4 + 4 * γ ^ 2 * δ ^ 2)) / 2)

/-- **Critical delay.** `d⋆ = arcsin (ω⋆ / γ) / ω⋆` with `ω⋆ = criticalFrequency γ δ`; with
`a / 0 = 0` it is `0` when `ω⋆ = 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
display after Eq. (29). -/
noncomputable def criticalDelay (γ δ : ℝ) : ℝ :=
  arcsin (criticalFrequency γ δ / γ) / criticalFrequency γ δ

/-- **Real and imaginary parts of the characteristic equation.** With `z = x + i y`,
`charFun γ δ d z = 0` iff `x ^ 2 - y ^ 2 + δ x + γ δ e^{-x d} cos (y d) = 0` and
`2 x y + δ y - γ δ e^{-x d} sin (y d) = 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
Eq. (28). -/
theorem charFun_eq_zero_iff {γ δ d : ℝ} {z : ℂ} :
    charFun γ δ d z = 0 ↔
      z.re ^ 2 - z.im ^ 2 + δ * z.re + γ * δ * exp (-(z.re * d)) * cos (z.im * d) = 0 ∧
      2 * z.re * z.im + δ * z.im - γ * δ * exp (-(z.re * d)) * sin (z.im * d) = 0 := by
  rw [charFun, Complex.ext_iff]
  simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re, Complex.exp_im, Complex.neg_re,
    Complex.neg_im, Complex.zero_re, Complex.zero_im, mul_zero, zero_mul, sub_zero, add_zero,
    zero_add, cos_neg, sin_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- Auxiliary: `δ ^ 2 ≤ √(δ ^ 4 + 4 γ ^ 2 δ ^ 2)`. -/
private theorem sq_le_sqrt (γ δ : ℝ) : δ ^ 2 ≤ √(δ ^ 4 + 4 * γ ^ 2 * δ ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (γ * δ)])

/-- **Square of the critical frequency.** `ω⋆ ^ 2 = (-δ ^ 2 + √(δ ^ 4 + 4 γ ^ 2 δ ^ 2)) / 2`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
display after Eq. (29). -/
theorem criticalFrequency_sq (γ δ : ℝ) :
    criticalFrequency γ δ ^ 2 = (-δ ^ 2 + √(δ ^ 4 + 4 * γ ^ 2 * δ ^ 2)) / 2 := by
  rw [criticalFrequency, sq_sqrt (by linarith [sq_le_sqrt γ δ])]

/-- **Defining equation of the critical frequency.** `ω⋆ ^ 2 (ω⋆ ^ 2 + δ ^ 2) = γ ^ 2 δ ^ 2`,
the modulus condition `|i ω (δ + i ω)| = γ δ` for a purely imaginary root `i ω`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
Eq. (29) (sum of the squares of its two equations). -/
theorem criticalFrequency_sq_mul (γ δ : ℝ) :
    criticalFrequency γ δ ^ 2 * (criticalFrequency γ δ ^ 2 + δ ^ 2) = γ ^ 2 * δ ^ 2 := by
  rw [criticalFrequency_sq]
  have h := sq_sqrt (show 0 ≤ δ ^ 4 + 4 * γ ^ 2 * δ ^ 2 by positivity)
  nlinarith [h]

/-- **Positivity of the critical frequency.** `ω⋆ > 0` for `γ ≠ 0` and `δ ≠ 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
display after Eq. (29). -/
theorem criticalFrequency_pos {γ δ : ℝ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    0 < criticalFrequency γ δ := by
  rw [criticalFrequency, Real.sqrt_pos]
  have hlt : δ ^ 2 < √(δ ^ 4 + 4 * γ ^ 2 * δ ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    have : 0 < γ ^ 2 * δ ^ 2 := by positivity
    nlinarith
  linarith

/-- **The critical frequency is less than `γ`.** `ω⋆ < γ` for `γ > 0` and `δ ≠ 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
Eq. (29) (`ω = γ sin (ω d)`). -/
theorem criticalFrequency_lt {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ ≠ 0) :
    criticalFrequency γ δ < γ := by
  have hω := criticalFrequency_pos hγ.ne' hδ
  have h := criticalFrequency_sq_mul γ δ
  by_contra hle
  push Not at hle
  have h2 : γ ^ 2 ≤ criticalFrequency γ δ ^ 2 := by gcongr
  have : 0 < γ ^ 2 * γ ^ 2 := by positivity
  nlinarith

/-- Auxiliary: a nonnegative `y` with `y ^ 2 (y ^ 2 + δ ^ 2) ≤ γ ^ 2 δ ^ 2` is at most `ω⋆`. -/
private theorem le_criticalFrequency {γ δ y : ℝ}
    (h : y ^ 2 * (y ^ 2 + δ ^ 2) ≤ γ ^ 2 * δ ^ 2) : y ≤ criticalFrequency γ δ := by
  by_contra hlt
  push Not at hlt
  have hω0 : 0 ≤ criticalFrequency γ δ := Real.sqrt_nonneg _
  have h2 : criticalFrequency γ δ ^ 2 < y ^ 2 := by gcongr
  have := criticalFrequency_sq_mul γ δ
  nlinarith [sq_nonneg (criticalFrequency γ δ), sq_nonneg δ]

/-- **Arctangent form of the critical delay.** For `γ, δ > 0`,
`d⋆ = arctan (δ / ω⋆) / ω⋆`, that is `arcsin (ω⋆ / γ) = arctan (δ / ω⋆)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
Eq. (29) (quotient of its two equations, `tan (ω d) = δ / ω`). -/
theorem criticalDelay_eq_arctan {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    criticalDelay γ δ = arctan (δ / criticalFrequency γ δ) / criticalFrequency γ δ := by
  set ω := criticalFrequency γ δ with hωdef
  have hω : 0 < ω := criticalFrequency_pos hγ.ne' hδ.ne'
  have h := criticalFrequency_sq_mul γ δ
  rw [criticalDelay, ← hωdef, arctan_eq_arcsin]
  congr 2
  have hs : √(1 + (δ / ω) ^ 2) = γ * δ / ω ^ 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    nlinarith [h]
  rw [hs]
  field_simp

/-- **Characteristic roots for delays shorter than the critical delay.** For `γ, δ > 0` and
`0 ≤ d < d⋆ = criticalDelay γ δ`, every root of `z ^ 2 + δ z + γ δ e^{-z d} = 0` has negative
real part.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3, and
Appendix G, Eqs. (27)–(29). -/
theorem re_neg_of_charFun_eq_zero {γ δ d : ℝ} {z : ℂ} (hγ : 0 < γ) (hδ : 0 < δ) (hd : 0 ≤ d)
    (hdc : d < criticalDelay γ δ) (hz : charFun γ δ d z = 0) : z.re < 0 := by
  by_contra hx
  push Not at hx
  obtain ⟨h1, h2⟩ := charFun_eq_zero_iff.1 hz
  set x := z.re
  set y := z.im
  set A := γ * δ * exp (-(x * d)) with hA
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ γ * δ := by
    have : exp (-(x * d)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    calc A = γ * δ * exp (-(x * d)) := rfl
      _ ≤ γ * δ * 1 := by gcongr
      _ = γ * δ := mul_one _
  set Y := |y| with hYdef
  have hcos : A * cos (Y * d) = Y ^ 2 - x ^ 2 - δ * x := by
    have : cos (Y * d) = cos (y * d) := by
      rw [hYdef, show |y| * d = |y * d| by rw [abs_mul, abs_of_nonneg hd], cos_abs]
    rw [this, sq_abs]
    linarith
  have hsin : A * sin (Y * d) = Y * (2 * x + δ) := by
    rcases abs_cases y with ⟨hy, -⟩ | ⟨hy, -⟩
    · rw [hYdef, hy]; linarith
    · rw [hYdef, hy, neg_mul, sin_neg]; linarith
  rcases (abs_nonneg y).eq_or_lt with hY0 | hYpos
  · -- `y = 0`: the real part is positive
    have : Y = 0 := hY0.symm
    rw [this, zero_mul, cos_zero, mul_one] at hcos
    nlinarith
  · have hY : 0 < Y := hYpos
    -- modulus bound: `Y ≤ ω⋆`
    have hmod : (Y ^ 2 - x ^ 2 - δ * x) ^ 2 + (Y * (2 * x + δ)) ^ 2 = A ^ 2 := by
      rw [← hcos, ← hsin]
      have := sin_sq_add_cos_sq (Y * d)
      nlinarith [this]
    have hYle : Y ≤ criticalFrequency γ δ := by
      apply le_criticalFrequency
      have hexp : (Y ^ 2 - x ^ 2 - δ * x) ^ 2 + (Y * (2 * x + δ)) ^ 2 =
          (x ^ 2 + Y ^ 2) * ((x + δ) ^ 2 + Y ^ 2) := by ring
      have hge : Y ^ 2 * (Y ^ 2 + δ ^ 2) ≤ (x ^ 2 + Y ^ 2) * ((x + δ) ^ 2 + Y ^ 2) := by
        have h1' : Y ^ 2 ≤ x ^ 2 + Y ^ 2 := by nlinarith
        have h2' : Y ^ 2 + δ ^ 2 ≤ (x + δ) ^ 2 + Y ^ 2 := by nlinarith
        calc Y ^ 2 * (Y ^ 2 + δ ^ 2) ≤ (x ^ 2 + Y ^ 2) * (Y ^ 2 + δ ^ 2) := by gcongr
          _ ≤ (x ^ 2 + Y ^ 2) * ((x + δ) ^ 2 + Y ^ 2) := by gcongr
      have hA2 : A ^ 2 ≤ (γ * δ) ^ 2 := by gcongr
      nlinarith [hexp, hmod]
    -- phase bound: `arctan (δ / Y) ≤ Y d`
    have hphase : arctan (δ / Y) ≤ Y * d := by
      by_contra hlt
      push Not at hlt
      have hYd0 : 0 ≤ Y * d := mul_nonneg hY.le hd
      have hYd1 : Y * d < π / 2 := hlt.trans (arctan_lt_pi_div_two _)
      have hc : 0 < cos (Y * d) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hYd1⟩
      have htan : tan (Y * d) < δ / Y := by
        rw [← arctan_tan (by linarith [pi_pos]) hYd1] at hlt
        exact arctan_strictMono.lt_iff_lt.1 hlt
      rw [tan_eq_sin_div_cos, div_lt_div_iff₀ hc hY] at htan
      have : Y * (A * sin (Y * d)) < δ * (A * cos (Y * d)) := by nlinarith
      rw [hsin, hcos] at this
      nlinarith [mul_nonneg hx (sq_nonneg Y), mul_nonneg hx hδ.le, mul_nonneg hx hx]
    -- hence `d ≥ d⋆`
    have hω : 0 < criticalFrequency γ δ := criticalFrequency_pos hγ.ne' hδ.ne'
    have hge : criticalDelay γ δ ≤ d := by
      rw [criticalDelay_eq_arctan hγ hδ]
      have ha : arctan (δ / criticalFrequency γ δ) ≤ arctan (δ / Y) :=
        arctan_strictMono.monotone (div_le_div_of_nonneg_left hδ.le hY hYle)
      have ha0 : 0 ≤ arctan (δ / criticalFrequency γ δ) :=
        (arctan_nonneg).2 (div_nonneg hδ.le hω.le)
      calc arctan (δ / criticalFrequency γ δ) / criticalFrequency γ δ
          ≤ arctan (δ / Y) / criticalFrequency γ δ := by gcongr
        _ ≤ arctan (δ / Y) / Y := by
          apply div_le_div_of_nonneg_left (ha0.trans ha) hY hYle
        _ ≤ d := by rw [div_le_iff₀ hY]; linarith
    linarith

/-- **Characteristic roots without shift.** For `γ, δ > 0`, every root of
`z ^ 2 + δ z + γ δ = 0` (the case `d = 0`, an exponential delay kernel) has negative real part.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 2, and
Appendix G, Eq. (26). -/
theorem re_neg_of_charFun_zero_eq_zero {γ δ : ℝ} {z : ℂ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hz : charFun γ δ 0 z = 0) : z.re < 0 := by
  refine re_neg_of_charFun_eq_zero hγ hδ le_rfl ?_ hz
  have hω := criticalFrequency_pos hγ.ne' hδ.ne'
  rw [criticalDelay]
  exact div_pos (arcsin_pos.2 (div_pos hω hγ)) hω

/-- Auxiliary: `ω⋆ d⋆ = arcsin (ω⋆ / γ)`. -/
private theorem criticalFrequency_mul_criticalDelay {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    criticalFrequency γ δ * criticalDelay γ δ = arcsin (criticalFrequency γ δ / γ) := by
  have hω := criticalFrequency_pos hγ.ne' hδ.ne'
  rw [criticalDelay]
  field_simp

/-- Auxiliary: `cos (arcsin (ω⋆ / γ)) = ω⋆ ^ 2 / (γ δ)`. -/
private theorem cos_arcsin_criticalFrequency {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    cos (arcsin (criticalFrequency γ δ / γ)) = criticalFrequency γ δ ^ 2 / (γ * δ) := by
  set ω := criticalFrequency γ δ with hωdef
  have h := criticalFrequency_sq_mul γ δ
  rw [cos_arcsin, Real.sqrt_eq_iff_mul_self_eq _ (by positivity)]
  · field_simp
    nlinarith [h]
  · have hlt := criticalFrequency_lt hγ hδ.ne'
    have hω := criticalFrequency_pos hγ.ne' hδ.ne'
    rw [← hωdef] at hlt hω
    have : (ω / γ) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      gcongr
    linarith

/-- **Purely imaginary root at the critical delay.** For `γ, δ > 0`, `i ω⋆` is a root of
`z ^ 2 + δ z + γ δ e^{-z d⋆} = 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
Eq. (29) and the display after it. -/
theorem charFun_criticalDelay_I_mul {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    charFun γ δ (criticalDelay γ δ) (Complex.I * criticalFrequency γ δ) = 0 := by
  have hω := criticalFrequency_pos hγ.ne' hδ.ne'
  have hlt := criticalFrequency_lt hγ hδ.ne'
  rw [charFun_eq_zero_iff]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, zero_mul, one_mul, sub_zero, zero_add, mul_zero, neg_zero, exp_zero,
    criticalFrequency_mul_criticalDelay hγ hδ, cos_arcsin_criticalFrequency hγ hδ]
  rw [sin_arcsin (by linarith [div_pos hω hγ]) ((div_le_one hγ).2 hlt.le)]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **Conjugate imaginary root at the critical delay.** For `γ, δ > 0`, `-i ω⋆` is a root of
`z ^ 2 + δ z + γ δ e^{-z d⋆} = 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
Eq. (29) and the display after it. -/
theorem charFun_criticalDelay_neg_I_mul {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    charFun γ δ (criticalDelay γ δ) (-(Complex.I * criticalFrequency γ δ)) = 0 := by
  have hω := criticalFrequency_pos hγ.ne' hδ.ne'
  have hlt := criticalFrequency_lt hγ hδ.ne'
  rw [charFun_eq_zero_iff]
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, one_mul, sub_zero,
    zero_add, mul_zero, neg_zero, exp_zero, neg_mul, cos_neg, sin_neg,
    criticalFrequency_mul_criticalDelay hγ hδ, cos_arcsin_criticalFrequency hγ hδ]
  rw [sin_arcsin (by linarith [div_pos hω hγ]) ((div_le_one hγ).2 hlt.le)]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Auxiliary: `arcsin u / u` is strictly increasing on `(0, 1]`. -/
private theorem arcsin_div_lt_arcsin_div {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    arcsin u / u < arcsin v / v := by
  have ha : 0 < arcsin u := arcsin_pos.2 hu
  have hab : arcsin u < arcsin v := arcsin_lt_arcsin (by linarith) huv hv
  have hb : arcsin v ≤ π / 2 := arcsin_le_pi_div_two v
  have hθ0 : 0 < arcsin u / arcsin v := div_pos ha (ha.trans hab)
  have hθ1 : arcsin u / arcsin v < 1 := (div_lt_one (ha.trans hab)).2 hab
  have hconc := strictConcaveOn_sin_Icc.2 (x := arcsin v) (y := 0)
    ⟨(ha.trans hab).le, hb.trans (by linarith [pi_pos])⟩ ⟨le_rfl, pi_pos.le⟩
    (ha.trans hab).ne' hθ0 (sub_pos.2 hθ1) (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero] at hconc
  have hsa : sin (arcsin u) = u := sin_arcsin (by linarith) (by linarith)
  have hsb : sin (arcsin v) = v := sin_arcsin (by linarith) hv
  have hbne : arcsin v ≠ 0 := (ha.trans hab).ne'
  have harg : arcsin u / arcsin v * arcsin v = arcsin u := by
    field_simp
  rw [harg, hsa, hsb, div_mul_eq_mul_div, div_lt_iff₀ (ha.trans hab)] at hconc
  rw [div_lt_div_iff₀ hu (hu.trans huv)]
  linarith [mul_comm u (arcsin v)]

/-- Auxiliary: `ω⋆` is strictly increasing in `δ > 0`. -/
private theorem criticalFrequency_lt_criticalFrequency {γ δ₁ δ₂ : ℝ} (hγ : 0 < γ)
    (hδ₁ : 0 < δ₁) (h : δ₁ < δ₂) : criticalFrequency γ δ₁ < criticalFrequency γ δ₂ := by
  have hδ₂ : 0 < δ₂ := hδ₁.trans h
  have e₁ := criticalFrequency_sq_mul γ δ₁
  have e₂ := criticalFrequency_sq_mul γ δ₂
  have l₁ := criticalFrequency_lt hγ hδ₁.ne'
  have l₂ := criticalFrequency_lt hγ hδ₂.ne'
  have p₁ := criticalFrequency_pos hγ.ne' hδ₁.ne'
  have p₂ := criticalFrequency_pos hγ.ne' hδ₂.ne'
  set a := criticalFrequency γ δ₁
  set b := criticalFrequency γ δ₂
  by_contra hle
  push Not at hle
  have ha2 : a ^ 2 < γ ^ 2 := by gcongr
  have hb2 : b ^ 2 < γ ^ 2 := by gcongr
  have hba : b ^ 2 ≤ a ^ 2 := by gcongr
  -- `δ ^ 2 (γ ^ 2 - ω⋆ ^ 2) = ω⋆ ^ 4`
  have f₁ : δ₁ ^ 2 * (γ ^ 2 - a ^ 2) = (a ^ 2) ^ 2 := by nlinarith
  have f₂ : δ₂ ^ 2 * (γ ^ 2 - b ^ 2) = (b ^ 2) ^ 2 := by nlinarith
  have hsq : δ₁ ^ 2 < δ₂ ^ 2 := by gcongr
  have : δ₂ ^ 2 * (γ ^ 2 - b ^ 2) ≤ δ₁ ^ 2 * (γ ^ 2 - b ^ 2) := by
    have h4 : (b ^ 2) ^ 2 ≤ (a ^ 2) ^ 2 := by gcongr
    have h5 : δ₁ ^ 2 * (γ ^ 2 - a ^ 2) ≤ δ₁ ^ 2 * (γ ^ 2 - b ^ 2) := by gcongr
    linarith
  have hpos : 0 < γ ^ 2 - b ^ 2 := by linarith
  nlinarith

/-- **Monotonicity of the critical delay.** For `γ > 0`, `δ ↦ d⋆` is strictly increasing on
`(0, ∞)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3
("As δ grows from 0 to ∞, d⋆ grows"). -/
theorem criticalDelay_strictMonoOn {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (criticalDelay γ) (Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ h
  have hω₁ := criticalFrequency_pos hγ.ne' (ne_of_gt hδ₁)
  have hω₂ := criticalFrequency_pos hγ.ne' (ne_of_gt hδ₂)
  have hlt := criticalFrequency_lt_criticalFrequency hγ hδ₁ h
  have hle1 := criticalFrequency_lt hγ (ne_of_gt hδ₂)
  have key := arcsin_div_lt_arcsin_div (div_pos hω₁ hγ) (div_lt_div_of_pos_right hlt hγ)
    ((div_le_one hγ).2 hle1.le)
  have e₁ : criticalDelay γ δ₁ = arcsin (criticalFrequency γ δ₁ / γ) /
      (criticalFrequency γ δ₁ / γ) / γ := by
    rw [criticalDelay]; field_simp
  have e₂ : criticalDelay γ δ₂ = arcsin (criticalFrequency γ δ₂ / γ) /
      (criticalFrequency γ δ₂ / γ) / γ := by
    rw [criticalDelay]; field_simp
  rw [e₁, e₂]
  exact div_lt_div_of_pos_right key hγ

/-- **Small-`δ` limit of the critical delay.** For `γ > 0`, `d⋆ → 1 / γ` as `δ → 0⁺`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3
("d⋆ grows from 1/γ"). -/
theorem tendsto_criticalDelay_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (criticalDelay γ) (𝓝[>] 0) (𝓝 (1 / γ)) := by
  -- `u = ω⋆ / γ → 0` with `u ≠ 0`
  have hbound : ∀ δ, 0 < δ → criticalFrequency γ δ ≤ √(γ * δ) := by
    intro δ hδ
    apply Real.le_sqrt_of_sq_le
    have h := criticalFrequency_sq_mul γ δ
    have hw : 0 ≤ criticalFrequency γ δ ^ 2 := sq_nonneg _
    have hw2 : (criticalFrequency γ δ ^ 2) ^ 2 ≤ (γ * δ) ^ 2 := by
      nlinarith [mul_nonneg hw (sq_nonneg δ)]
    by_contra hlt
    push Not at hlt
    have hγδ : 0 < γ * δ := mul_pos hγ hδ
    have : (γ * δ) ^ 2 < (criticalFrequency γ δ ^ 2) ^ 2 := by gcongr
    linarith
  have hω0 : Tendsto (criticalFrequency γ) (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto (fun δ => √(γ * δ)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun δ => √(γ * δ)) (𝓝 0) (𝓝 (√(γ * 0))) :=
        ((continuous_const.mul continuous_id).sqrt).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
    · exact Filter.Eventually.of_forall fun δ => Real.sqrt_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using hbound δ hδ
  have hu : Tendsto (fun δ => criticalFrequency γ δ / γ) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using hω0.div_const γ
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (div_pos (criticalFrequency_pos hγ.ne' (ne_of_gt hδ)) hγ).ne'
  have hd : HasDerivAt arcsin 1 0 := by
    simpa using hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have hslope : Tendsto (fun u => arcsin u / u) (𝓝[≠] 0) (𝓝 1) := by
    have := (hasDerivAt_iff_tendsto_slope).1 hd
    refine this.congr fun u => ?_
    simp [slope_def_field, div_eq_inv_mul]
  have hcomp := (hslope.comp hu).div_const γ
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hω := criticalFrequency_pos hγ.ne' (ne_of_gt hδ)
  simp only [Function.comp, criticalDelay]
  field_simp

/-- **Large-`δ` limit of the critical delay.** For `γ > 0`, `d⋆ → π / (2 γ)` as `δ → ∞`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3
("d⋆ grows from 1/γ to π/(2γ)"). -/
theorem tendsto_criticalDelay_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (criticalDelay γ) atTop (𝓝 (π / (2 * γ))) := by
  -- `γ ^ 2 - ω⋆ ^ 2 = ω⋆ ^ 4 / δ ^ 2 ≤ γ ^ 4 / δ ^ 2`
  have hgap : ∀ δ, 0 < δ → γ ^ 2 - criticalFrequency γ δ ^ 2 ≤ γ ^ 4 / δ ^ 2 := by
    intro δ hδ
    have h := criticalFrequency_sq_mul γ δ
    have hlt := criticalFrequency_lt hγ hδ.ne'
    have hω := criticalFrequency_pos hγ.ne' hδ.ne'
    have hw : criticalFrequency γ δ ^ 2 < γ ^ 2 := by gcongr
    rw [le_div_iff₀ (by positivity)]
    have hw4 : (criticalFrequency γ δ ^ 2) ^ 2 ≤ (γ ^ 2) ^ 2 := by gcongr
    nlinarith
  have hsq : Tendsto (fun δ => criticalFrequency γ δ ^ 2) atTop (𝓝 (γ ^ 2)) := by
    have h0 : Tendsto (fun δ : ℝ => γ ^ 4 / δ ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have hlow : Tendsto (fun δ : ℝ => γ ^ 2 - γ ^ 4 / δ ^ 2) atTop (𝓝 (γ ^ 2)) := by
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with δ hδ
      linarith [hgap δ hδ]
    · filter_upwards [eventually_gt_atTop 0] with δ hδ
      have hlt := criticalFrequency_lt hγ hδ.ne'
      have hω := criticalFrequency_pos hγ.ne' hδ.ne'
      nlinarith
  have hω : Tendsto (criticalFrequency γ) atTop (𝓝 γ) := by
    have := hsq.sqrt
    rw [Real.sqrt_sq hγ.le] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with δ hδ
    exact Real.sqrt_sq (criticalFrequency_pos hγ.ne' hδ.ne').le
  have hu : Tendsto (fun δ => criticalFrequency γ δ / γ) atTop (𝓝 1) := by
    simpa [div_self hγ.ne'] using hω.div_const γ
  have harc : Tendsto (fun δ => arcsin (criticalFrequency γ δ / γ)) atTop (𝓝 (π / 2)) := by
    have := (continuous_arcsin.tendsto 1).comp hu
    rwa [arcsin_one] at this
  have := harc.div hω hγ.ne'
  rw [div_div] at this
  exact this.congr fun δ => rfl

end MetaMathlibExt.ShiftedExponentialDelay
