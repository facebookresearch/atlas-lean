/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Beats of two harmonic waves

Superposition of two travelling harmonic waves of equal amplitude, the envelope and its beat
frequency, the intensity of two phasors of unequal amplitude, and the side bands of amplitude
modulation.

## i. Overview

`PhyslibExt.ClassicalMechanics.WaveEquation.Beats.beats_of_two_harmonic_waves` writes the sum of
two harmonic waves of equal amplitude as an envelope times a carrier, gives the squared envelope,
its period in time and its travelling form, the squared modulus of a sum of two phasors with its
extreme values, and the side-band decomposition of an amplitude-modulated carrier.

## ii. Key results

- `PhyslibExt.ClassicalMechanics.WaveEquation.Beats.beats_of_two_harmonic_waves`.

## iii. Table of contents

- A. Beats

## iv. References

OpenStax, *University Physics*, Vol. 1, §17.7 "Beats" (CC BY), Eq. (17.17) and the preceding
equal-amplitude derivation. This is the text the statements below are attributed to.

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), §§48-1 to 48-3,
https://www.feynmanlectures.caltech.edu/I_48.html. The roadmap page cites this chapter; its
online text was not reachable from the environment used here (HTTP 403), so nothing below is
attributed to it.
-/

namespace PhyslibExt.ClassicalMechanics.WaveEquation.Beats

open Real

/-! ## A. Beats -/

/-- **Beats of two harmonic waves.** Let $A, \omega_1, \omega_2, k_1, k_2$ be real numbers and
write $\Delta\omega = \omega_1 - \omega_2$ and $\Delta k = k_1 - k_2$.

1. For all real $t$ and $x$,
   $A\cos(\omega_1 t - k_1 x) + A\cos(\omega_2 t - k_2 x)
   = 2A\cos\left(\frac{\Delta\omega\,t - \Delta k\,x}{2}\right)
   \cos\left(\frac{\omega_1 + \omega_2}{2}t - \frac{k_1 + k_2}{2}x\right)$.
2. The squared envelope is
   $4A^2\cos^2\left(\frac{\Delta\omega\,t - \Delta k\,x}{2}\right)
   = 2A^2(1 + \cos(\Delta\omega\,t - \Delta k\,x))$.
3. If $\Delta\omega \ne 0$, then at every fixed $x$ the squared envelope, as a function of $t$, has
   period $2\pi/|\Delta\omega|$; when $A \ne 0$ no positive period is smaller, so its angular
   frequency is $|\Delta\omega|$.
4. If $\Delta k \ne 0$, the squared envelope is a function of $x - (\Delta\omega/\Delta k)\,t$.
5. For real $A_1, A_2 \ge 0$ and phases $\phi_1, \phi_2$,
   $|A_1 e^{i\phi_1} + A_2 e^{i\phi_2}|^2 = A_1^2 + A_2^2 + 2A_1A_2\cos(\phi_1 - \phi_2)$, which
   lies between $(A_1 - A_2)^2$ and $(A_1 + A_2)^2$, equals $(A_1 + A_2)^2$ when
   $\phi_1 = \phi_2$, and equals $(A_1 - A_2)^2$ when $\phi_1 - \phi_2 = \pi$.
6. For real $\mu, \Omega, \omega, t$,
   $(1 + \mu\cos(\Omega t))\cos(\omega t)
   = \cos(\omega t) + \frac{\mu}{2}\cos((\omega + \Omega)t)
   + \frac{\mu}{2}\cos((\omega - \Omega)t)$.

Derived here: the factorization of item 1 at arbitrary $x$ (the source displays it at $x = 0$;
cosine is even, so the sign convention agrees), the squared-envelope identity of item 2, the
exact period and its minimality in item 3, the travelling form of item 4, and the whole of items
5 and 6.

Source: OpenStax, *University Physics*, Vol. 1, §17.7 "Beats", Eq. (17.17) and the preceding
equal-amplitude derivation (LibreTexts mirror), for the factorization at $x = 0$ and the beat
frequency $|\Delta\omega|$. -/
theorem beats_of_two_harmonic_waves (A ω₁ ω₂ k₁ k₂ : ℝ) :
    (∀ t x : ℝ, A * cos (ω₁ * t - k₁ * x) + A * cos (ω₂ * t - k₂ * x) =
      2 * A * cos (((ω₁ - ω₂) * t - (k₁ - k₂) * x) / 2) *
        cos ((ω₁ + ω₂) / 2 * t - (k₁ + k₂) / 2 * x)) ∧
    (∀ t x : ℝ, 4 * A ^ 2 * cos (((ω₁ - ω₂) * t - (k₁ - k₂) * x) / 2) ^ 2 =
      2 * A ^ 2 * (1 + cos ((ω₁ - ω₂) * t - (k₁ - k₂) * x))) ∧
    (ω₁ ≠ ω₂ → ∀ x : ℝ,
      Function.Periodic (fun t => 2 * A ^ 2 * (1 + cos ((ω₁ - ω₂) * t - (k₁ - k₂) * x)))
          (2 * π / |ω₁ - ω₂|) ∧
        (A ≠ 0 → ∀ p : ℝ, 0 < p →
          Function.Periodic (fun t => 2 * A ^ 2 * (1 + cos ((ω₁ - ω₂) * t - (k₁ - k₂) * x))) p →
            2 * π / |ω₁ - ω₂| ≤ p)) ∧
    (k₁ ≠ k₂ → ∃ g : ℝ → ℝ, ∀ t x : ℝ,
      2 * A ^ 2 * (1 + cos ((ω₁ - ω₂) * t - (k₁ - k₂) * x)) =
        g (x - (ω₁ - ω₂) / (k₁ - k₂) * t)) ∧
    (∀ A₁ A₂ φ₁ φ₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ →
      ‖(A₁ : ℂ) * Complex.exp (φ₁ * Complex.I) + A₂ * Complex.exp (φ₂ * Complex.I)‖ ^ 2 =
          A₁ ^ 2 + A₂ ^ 2 + 2 * A₁ * A₂ * cos (φ₁ - φ₂) ∧
        (A₁ - A₂) ^ 2 ≤ A₁ ^ 2 + A₂ ^ 2 + 2 * A₁ * A₂ * cos (φ₁ - φ₂) ∧
        A₁ ^ 2 + A₂ ^ 2 + 2 * A₁ * A₂ * cos (φ₁ - φ₂) ≤ (A₁ + A₂) ^ 2 ∧
        (φ₁ = φ₂ → A₁ ^ 2 + A₂ ^ 2 + 2 * A₁ * A₂ * cos (φ₁ - φ₂) = (A₁ + A₂) ^ 2) ∧
        (φ₁ - φ₂ = π → A₁ ^ 2 + A₂ ^ 2 + 2 * A₁ * A₂ * cos (φ₁ - φ₂) = (A₁ - A₂) ^ 2)) ∧
    (∀ μ Ω ω t : ℝ, (1 + μ * cos (Ω * t)) * cos (ω * t) =
      cos (ω * t) + μ / 2 * cos ((ω + Ω) * t) + μ / 2 * cos ((ω - Ω) * t)) := by
  refine ⟨fun t x => ?_, fun t x => ?_, fun hω x => ⟨fun t => ?_, fun hA p hp hper => ?_⟩,
    fun hk => ?_, fun A₁ A₂ φ₁ φ₂ hA₁ hA₂ => ?_, fun μ Ω ω t => ?_⟩
  · rw [← mul_add, cos_add_cos,
      show (ω₁ * t - k₁ * x + (ω₂ * t - k₂ * x)) / 2 = (ω₁ + ω₂) / 2 * t - (k₁ + k₂) / 2 * x by
        ring,
      show (ω₁ * t - k₁ * x - (ω₂ * t - k₂ * x)) / 2 = ((ω₁ - ω₂) * t - (k₁ - k₂) * x) / 2 by
        ring]
    ring
  · rw [cos_sq, show 2 * (((ω₁ - ω₂) * t - (k₁ - k₂) * x) / 2) =
      (ω₁ - ω₂) * t - (k₁ - k₂) * x by ring]
    ring
  · have hΔ : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hω
    simp only
    rw [show (ω₁ - ω₂) * (t + 2 * π / |ω₁ - ω₂|) - (k₁ - k₂) * x =
      ((ω₁ - ω₂) * t - (k₁ - k₂) * x) + (ω₁ - ω₂) * (2 * π / |ω₁ - ω₂|) by ring]
    rcases lt_or_gt_of_ne hΔ with h | h
    · rw [abs_of_neg h, show (ω₁ - ω₂) * (2 * π / -(ω₁ - ω₂)) = -(2 * π) by field_simp,
        ← sub_eq_add_neg, cos_sub_two_pi]
    · rw [abs_of_pos h, show (ω₁ - ω₂) * (2 * π / (ω₁ - ω₂)) = 2 * π by field_simp,
        cos_add_two_pi]
  · have hΔ : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hω
    set c := (k₁ - k₂) * x
    have hf := hper (c / (ω₁ - ω₂))
    simp only at hf
    rw [show (ω₁ - ω₂) * (c / (ω₁ - ω₂) + p) - c = (ω₁ - ω₂) * p by field_simp; ring,
      show (ω₁ - ω₂) * (c / (ω₁ - ω₂)) - c = 0 by field_simp; ring, cos_zero] at hf
    have hA2 : 0 < 2 * A ^ 2 := by positivity
    have hcos : cos ((ω₁ - ω₂) * p) = 1 := by
      have := mul_left_cancel₀ hA2.ne' hf
      linarith
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp hcos
    have hn0 : n ≠ 0 := by
      rintro rfl
      have : (ω₁ - ω₂) * p = 0 := by simpa using hn.symm
      exact mul_ne_zero hΔ hp.ne' this
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have habs := congrArg abs hn
    simp only [abs_mul, abs_two, abs_of_pos pi_pos, abs_of_pos hp] at habs
    rw [div_le_iff₀ (abs_pos.mpr hΔ)]
    nlinarith [pi_pos]
  · have hΔ : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hk
    refine ⟨fun u => 2 * A ^ 2 * (1 + cos ((k₁ - k₂) * u)), fun t x => ?_⟩
    simp only
    rw [show (k₁ - k₂) * (x - (ω₁ - ω₂) / (k₁ - k₂) * t) =
      -((ω₁ - ω₂) * t - (k₁ - k₂) * x) by field_simp; ring, cos_neg]
  · have hre : ((A₁ : ℂ) * Complex.exp (φ₁ * Complex.I) +
        A₂ * Complex.exp (φ₂ * Complex.I)).re = A₁ * cos φ₁ + A₂ * cos φ₂ := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : ((A₁ : ℂ) * Complex.exp (φ₁ * Complex.I) +
        A₂ * Complex.exp (φ₂ * Complex.I)).im = A₁ * sin φ₁ + A₂ * sin φ₂ := by
      simp [Complex.exp_ofReal_mul_I_im]
    have hsq : ‖(A₁ : ℂ) * Complex.exp (φ₁ * Complex.I) + A₂ * Complex.exp (φ₂ * Complex.I)‖ ^ 2 =
        A₁ ^ 2 + A₂ ^ 2 + 2 * A₁ * A₂ * cos (φ₁ - φ₂) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, cos_sub]
      linear_combination A₁ ^ 2 * sin_sq_add_cos_sq φ₁ + A₂ ^ 2 * sin_sq_add_cos_sq φ₂
    have hprod : 0 ≤ A₁ * A₂ := mul_nonneg hA₁ hA₂
    refine ⟨hsq, ?_, ?_, fun h => ?_, fun h => ?_⟩
    · nlinarith [neg_one_le_cos (φ₁ - φ₂)]
    · nlinarith [cos_le_one (φ₁ - φ₂)]
    · rw [h, sub_self, cos_zero]
      ring
    · rw [h, cos_pi]
      ring
  · rw [show (ω + Ω) * t = ω * t + Ω * t by ring, show (ω - Ω) * t = ω * t - Ω * t by ring,
      cos_add, cos_sub]
    ring

end PhyslibExt.ClassicalMechanics.WaveEquation.Beats
