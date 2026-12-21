/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Harmonic seasonal regression

A harmonic seasonal regression fits a series $y(t)$, with $t$ in weeks, by least squares as
$a$ plus the seasonal component
$b\cos(\omega t) + c\sin(\omega t) + d\cos(2\omega t) + e\sin(2\omega t)$ plus an error
$\varepsilon(t)$, where $\omega = 2\pi/52.17$ is the annual angular frequency in radians per
week. This file defines the seasonal component and writes it in amplitude–phase form: with
$A_1 = \sqrt{b^2 + c^2}$, $A_2 = \sqrt{d^2 + e^2}$, $\varphi_1 = \arg(b + ci)$ and
$\varphi_2 = \arg(d + ei)$, which are $\operatorname{atan2}(c, b)$ and
$\operatorname{atan2}(e, d)$, the seasonal component is
$A_1\cos(\omega t - \varphi_1) + A_2\cos(2\omega t - \varphi_2)$. The amplitudes, the timing
of the annual peak and the ratio $A_2/(A_1 + A_2)$ follow. The results hold for every
$\omega \ne 0$ and all real coefficients, in particular for the least-squares estimates.

## Main definitions

* `Real.seasonalComponent ω b c d e`: the function
  $t \mapsto b\cos(\omega t) + c\sin(\omega t) + d\cos(2\omega t) + e\sin(2\omega t)$.

## Main results

* `Real.seasonalComponent_spec`: for $\omega \ne 0$, the amplitude–phase form; the ranges
  $[-A_1, A_1]$ and $[-A_2, A_2]$ of the annual and semi-annual harmonics; the invariance of the
  relative amplitudes $A_1/\bar y$ and $A_2/\bar y$ under a common rescaling; the annual peaks at
  $t \equiv \varphi_1/\omega \pmod{2\pi/\omega}$; and $A_2/(A_1 + A_2) \in [0, 1]$, equal to $0$
  for a purely annual pattern, at least $1 - A_1/A_2$, and equal to $1$, with two peaks in each
  period, for a purely semi-annual pattern.

## References

* H. Yu, W. J. Alonso, L. Feng, Y. Tan, Y. Shu, W. Yang and C. Viboud, *Characterization of
  regional influenza seasonality patterns in China and implications for vaccination strategies:
  spatio-temporal modeling of surveillance data*, PLoS Medicine 10(11) (2013), e1001552, Methods,
  "Estimates of Seasonal Characteristics". It prints the annual peak timing as $-\arctan(c/b)$,
  which is $-\varphi_1$ when $b > 0$, is $\pi - \varphi_1$ modulo $2\pi$ when $b < 0$, and is
  undefined when $b = 0$; when $b \ne 0$ or $c \ne 0$, the annual harmonic peaks exactly at the
  $t$ with $t \equiv \varphi_1/\omega \pmod{2\pi/\omega}$ (`Real.seasonalComponent_spec`, item 4).
* W. J. Alonso, C. Viboud, L. Simonsen, E. W. Hirano, L. Z. Daufenbach and M. A. Miller,
  *Seasonality of influenza in Brazil: a traveling wave from the Amazon to the subtropics*,
  American Journal of Epidemiology 165(12) (2007), 1434–1442: the relative amplitudes, which Yu et
  al. take from it.
-/

@[expose] public section

open Set

namespace Real

/-- **Seasonal component of a harmonic seasonal regression.** For an angular frequency $\omega$
and real coefficients $b, c, d, e$, the function
$t \mapsto b\cos(\omega t) + c\sin(\omega t) + d\cos(2\omega t) + e\sin(2\omega t)$.

A weekly incidence series $y(t)$ (for instance, influenza-positive specimens standardized by the
number tested), with $t$ the week index and $\omega = 2\pi/52.17$ the annual angular frequency in
radians per week, is fitted by least squares as $a$ plus this function of $t$ plus an error
$\varepsilon(t)$, and this function is its seasonal component.
`Real.seasonalComponent_spec` writes it as
$A_1\cos(\omega t - \varphi_1) + A_2\cos(2\omega t - \varphi_2)$ with $A_1 = \sqrt{b^2 + c^2}$,
$A_2 = \sqrt{d^2 + e^2}$, $\varphi_1 = \operatorname{atan2}(c, b)$ and
$\varphi_2 = \operatorname{atan2}(e, d)$, and states what the amplitudes, the phase $\varphi_1$
and the ratio $A_2/(A_1 + A_2)$ say about the pattern. (Yu, Alonso, Feng, Tan, Shu, Yang and
Viboud, *PLoS Medicine* 10(11) (2013), e1001552, Methods.) -/
noncomputable def seasonalComponent (ω b c d e t : ℝ) : ℝ :=
  b * cos (ω * t) + c * sin (ω * t) + d * cos (2 * ω * t) + e * sin (2 * ω * t)

/-- A harmonic in amplitude–phase form:
$b\cos\theta + c\sin\theta = \sqrt{b^2 + c^2}\cos(\theta - \arg(b + ci))$. -/
private lemma mul_cos_add_mul_sin (b c θ : ℝ) :
    b * cos θ + c * sin θ = √(b ^ 2 + c ^ 2) * cos (θ - Complex.arg ⟨b, c⟩) := by
  have hn : ‖(⟨b, c⟩ : ℂ)‖ = √(b ^ 2 + c ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _
  have hb : ‖(⟨b, c⟩ : ℂ)‖ * cos (Complex.arg ⟨b, c⟩) = b := Complex.norm_mul_cos_arg _
  have hc : ‖(⟨b, c⟩ : ℂ)‖ * sin (Complex.arg ⟨b, c⟩) = c := Complex.norm_mul_sin_arg _
  rw [← hn, cos_sub]
  linear_combination -(cos θ) * hb - sin θ * hc

/-- For $A \ge 0$ and $\omega \ne 0$, $t \mapsto A\cos(\omega t - \varphi)$ takes exactly the
values in $[-A, A]$. -/
private lemma range_mul_cos_sub {A ω : ℝ} (hA : 0 ≤ A) (hω : ω ≠ 0) (φ : ℝ) :
    range (fun t ↦ A * cos (ω * t - φ)) = Icc (-A) A := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨by nlinarith [neg_one_le_cos (ω * t - φ)], by nlinarith [cos_le_one (ω * t - φ)]⟩
  · rintro ⟨h₁, h₂⟩
    rcases hA.eq_or_lt with rfl | hA
    · exact ⟨0, by simp only [zero_mul]; linarith⟩
    · obtain ⟨θ, hθ⟩ : y / A ∈ range cos := by
        rw [range_cos]
        exact ⟨by rw [le_div_iff₀ hA]; linarith, by rw [div_le_iff₀ hA]; linarith⟩
      refine ⟨(θ + φ) / ω, ?_⟩
      simp only
      rw [show ω * ((θ + φ) / ω) - φ = θ by field_simp; ring, hθ]
      field_simp

/-- For $A \ne 0$ and $\omega \ne 0$, $A\cos(\omega t - \varphi) = A$ exactly when
$t \equiv \varphi/\omega \pmod{2\pi/\omega}$. -/
private lemma mul_cos_sub_eq_self_iff {A ω : ℝ} (hA : A ≠ 0) (hω : ω ≠ 0) (φ t : ℝ) :
    A * cos (ω * t - φ) = A ↔ ∃ n : ℤ, t = φ / ω + n * (2 * π / ω) := by
  rw [mul_eq_left₀ hA, cos_eq_one_iff]
  refine exists_congr fun n ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · field_simp
    linarith
  · rw [h]
    field_simp
    ring

/-- **Amplitudes, annual peak and periodicity ratio of a seasonal component.** Let
$\omega \ne 0$ and let $b, c, d, e$ be real, with $A_1 = \sqrt{b^2 + c^2}$,
$A_2 = \sqrt{d^2 + e^2}$, $\varphi_1 = \arg(b + ci)$ and $\varphi_2 = \arg(d + ei)$, which are
$\operatorname{atan2}(c, b)$ and $\operatorname{atan2}(e, d)$, and let
$\rho = A_2/(A_1 + A_2)$, with the convention $x/0 = 0$, so that $\rho = 0$ when
$A_1 = A_2 = 0$. Then:

1. for every $t$, the seasonal component `Real.seasonalComponent ω b c d e t` equals
   $A_1\cos(\omega t - \varphi_1) + A_2\cos(2\omega t - \varphi_2)$;
2. the annual harmonic $t \mapsto b\cos(\omega t) + c\sin(\omega t)$ takes exactly the values
   in $[-A_1, A_1]$, and the semi-annual harmonic $t \mapsto d\cos(2\omega t) + e\sin(2\omega t)$
   exactly the values in $[-A_2, A_2]$: $A_1$ and $A_2$ are their amplitudes;
3. for every real $m$ and every $k > 0$, the relative amplitudes $A_1/m$ and $A_2/m$ do not
   change when $b, c, d, e$ and $m$ are all multiplied by $k$, as when the series is rescaled
   and $m = \bar y$ is its mean;
4. if $b \ne 0$ or $c \ne 0$, the annual harmonic takes its maximum $A_1$ exactly at the $t$
   with $t \equiv \varphi_1/\omega \pmod{2\pi/\omega}$;
5. $0 \le \rho \le 1$;
6. if $d = e = 0$ (a purely annual pattern), then $\rho = 0$;
7. if $d \ne 0$ or $e \ne 0$, then $1 - A_1/A_2 \le \rho$, so $\rho$ is within $A_1/A_2$
   of $1$ and is near $1$ when the semi-annual amplitude dominates;
8. if $b = c = 0$, and $d \ne 0$ or $e \ne 0$ (a purely semi-annual pattern), then
   $\rho = 1$, and the seasonal component takes its maximum $A_2$ exactly at the $t$ with
   $t \equiv \varphi_2/(2\omega) \pmod{\pi/\omega}$, which lie $\pi/\omega$ apart, half the
   annual period $2\pi/\omega$: two peaks in each period.

The coefficients are arbitrary, in particular the least-squares estimates. (Yu, Alonso, Feng,
Tan, Shu, Yang and Viboud, *PLoS Medicine* 10(11) (2013), e1001552, Methods; the relative
amplitudes after Alonso, Viboud, Simonsen, Hirano, Daufenbach and Miller, *American Journal of
Epidemiology* 165(12) (2007), 1434–1442.) -/
theorem seasonalComponent_spec {ω : ℝ} (hω : ω ≠ 0) (b c d e : ℝ) :
    (∀ t, seasonalComponent ω b c d e t =
      √(b ^ 2 + c ^ 2) * cos (ω * t - Complex.arg ⟨b, c⟩) +
        √(d ^ 2 + e ^ 2) * cos (2 * ω * t - Complex.arg ⟨d, e⟩)) ∧
    range (fun t ↦ b * cos (ω * t) + c * sin (ω * t)) =
      Icc (-√(b ^ 2 + c ^ 2)) √(b ^ 2 + c ^ 2) ∧
    range (fun t ↦ d * cos (2 * ω * t) + e * sin (2 * ω * t)) =
      Icc (-√(d ^ 2 + e ^ 2)) √(d ^ 2 + e ^ 2) ∧
    (∀ k m : ℝ, 0 < k →
      √((k * b) ^ 2 + (k * c) ^ 2) / (k * m) = √(b ^ 2 + c ^ 2) / m ∧
        √((k * d) ^ 2 + (k * e) ^ 2) / (k * m) = √(d ^ 2 + e ^ 2) / m) ∧
    ((b ≠ 0 ∨ c ≠ 0) → ∀ t, (b * cos (ω * t) + c * sin (ω * t) = √(b ^ 2 + c ^ 2) ↔
      ∃ n : ℤ, t = Complex.arg ⟨b, c⟩ / ω + n * (2 * π / ω))) ∧
    (0 ≤ √(d ^ 2 + e ^ 2) / (√(b ^ 2 + c ^ 2) + √(d ^ 2 + e ^ 2)) ∧
      √(d ^ 2 + e ^ 2) / (√(b ^ 2 + c ^ 2) + √(d ^ 2 + e ^ 2)) ≤ 1) ∧
    (d = 0 → e = 0 → √(d ^ 2 + e ^ 2) / (√(b ^ 2 + c ^ 2) + √(d ^ 2 + e ^ 2)) = 0) ∧
    ((d ≠ 0 ∨ e ≠ 0) → 1 - √(b ^ 2 + c ^ 2) / √(d ^ 2 + e ^ 2) ≤
      √(d ^ 2 + e ^ 2) / (√(b ^ 2 + c ^ 2) + √(d ^ 2 + e ^ 2))) ∧
    (b = 0 → c = 0 → (d ≠ 0 ∨ e ≠ 0) →
      √(d ^ 2 + e ^ 2) / (√(b ^ 2 + c ^ 2) + √(d ^ 2 + e ^ 2)) = 1 ∧
        ∀ t, (seasonalComponent ω b c d e t = √(d ^ 2 + e ^ 2) ↔
          ∃ n : ℤ, t = Complex.arg ⟨d, e⟩ / (2 * ω) + n * (π / ω))) := by
  have hω₂ : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
  have hA₁ : 0 ≤ √(b ^ 2 + c ^ 2) := sqrt_nonneg _
  have hA₂ : 0 ≤ √(d ^ 2 + e ^ 2) := sqrt_nonneg _
  have hpos {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < √(x ^ 2 + y ^ 2) :=
    sqrt_pos.2 (by rcases h with h | h <;> positivity)
  have hannual : (fun t ↦ b * cos (ω * t) + c * sin (ω * t)) =
      fun t ↦ √(b ^ 2 + c ^ 2) * cos (ω * t - Complex.arg ⟨b, c⟩) :=
    funext fun t ↦ mul_cos_add_mul_sin b c (ω * t)
  have hsemi : (fun t ↦ d * cos (2 * ω * t) + e * sin (2 * ω * t)) =
      fun t ↦ √(d ^ 2 + e ^ 2) * cos (2 * ω * t - Complex.arg ⟨d, e⟩) :=
    funext fun t ↦ mul_cos_add_mul_sin d e (2 * ω * t)
  refine ⟨fun t ↦ ?_, ?_, ?_, fun k m hk ↦ ?_, fun hbc t ↦ ?_, ⟨?_, ?_⟩, fun hd he ↦ ?_,
    fun hde ↦ ?_, fun hb hc hde ↦ ⟨?_, fun t ↦ ?_⟩⟩
  · rw [seasonalComponent, ← mul_cos_add_mul_sin b c, ← mul_cos_add_mul_sin d e]
    ring
  · rw [hannual, range_mul_cos_sub hA₁ hω]
  · rw [hsemi, range_mul_cos_sub hA₂ hω₂]
  · have hsq (x y : ℝ) : √((k * x) ^ 2 + (k * y) ^ 2) = k * √(x ^ 2 + y ^ 2) := by
      rw [show (k * x) ^ 2 + (k * y) ^ 2 = k ^ 2 * (x ^ 2 + y ^ 2) by ring, sqrt_mul (sq_nonneg k),
        sqrt_sq hk.le]
    rw [hsq, hsq, mul_div_mul_left _ _ hk.ne', mul_div_mul_left _ _ hk.ne']
    exact ⟨rfl, rfl⟩
  · rw [mul_cos_add_mul_sin b c, mul_cos_sub_eq_self_iff (hpos hbc).ne' hω]
  · positivity
  · exact div_le_one_of_le₀ (le_add_of_nonneg_left hA₁) (add_nonneg hA₁ hA₂)
  · simp [hd, he]
  · have h₂ := hpos hde
    rw [show 1 - √(b ^ 2 + c ^ 2) / √(d ^ 2 + e ^ 2) =
        (√(d ^ 2 + e ^ 2) - √(b ^ 2 + c ^ 2)) / √(d ^ 2 + e ^ 2) by field_simp,
      div_le_div_iff₀ h₂ (by positivity)]
    nlinarith [sq_nonneg √(b ^ 2 + c ^ 2)]
  · subst hb hc
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sqrt_zero,
      zero_add]
    exact div_self (hpos hde).ne'
  · subst hb hc
    simp only [seasonalComponent, zero_mul, zero_add]
    rw [mul_cos_add_mul_sin d e, mul_cos_sub_eq_self_iff (hpos hde).ne' hω₂,
      show 2 * π / (2 * ω) = π / ω by field_simp]

end Real
