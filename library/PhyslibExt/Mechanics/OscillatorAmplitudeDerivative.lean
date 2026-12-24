/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.OscillatorResponse
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PhyslibExt.EarthScience.DampedOscillator
import MathlibExt.Analysis.ScalarCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Frequency derivative of the steady displacement amplitude

For the driven mass-spring-damper `m x'' + c x' + k x = F₀ cos (ω t)` with `m, c, k, F₀ > 0`,
the displacement amplitude of the steady response, as a function of the driving frequency `ω`,
has an explicit derivative.

## i. Overview

The steady response is `particularResponse m c k F₀ ω`, the function
`t ↦ A cos (ω t) + B sin (ω t)` of the forced-response model, and its displacement amplitude is
the largest value of its absolute value over all times, `⨆ t, |particularResponse m c k F₀ ω t|`.
With the damping rate `p = atlasDamping m c = c / (2 m)` and the natural angular frequency
`ω₀ = atlasNaturalFrequency m k = √(k / m)`, the amplitude equals
`(F₀ / m) ((2 p ω) ^ 2 + (ω₀ ^ 2 - ω ^ 2) ^ 2) ^ (-1 / 2)`, and its derivative in `ω` is
`-2 F₀ ω (2 p ^ 2 + ω ^ 2 - ω₀ ^ 2) / (m ((2 p ω) ^ 2 + (ω₀ ^ 2 - ω ^ 2) ^ 2) ^ (3 / 2))`. The
derivative is two-sided at every real `ω`; on `ω ≥ 0` this contains the right derivative at
`ω = 0`.

## ii. Key results

- `hasFDerivAt_amplitude_particularResponse`: for `m, c, k, F₀ > 0`, the amplitude
  `ω ↦ ⨆ t, |particularResponse m c k F₀ ω t|` has the derivative above at every `ω`.

## iii. Table of contents

- A. The amplitude of a harmonic signal
- B. The frequency derivative

## iv. References

- `PhyslibExt.Mechanics.OscillatorResponse`: the steady-state coefficients and the particular
  response.
- `PhyslibExt.EarthScience.DampedOscillator`: the amplitude of the steady-state coefficients.
- Derived here from the repository page [Frequency derivative of the steady displacement
  amplitude](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Physics/classical-mechanics/particles-and-oscillations/practical-resonance/frequency-derivative-of-the-amplitude.md),
  which credits [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (ed. 6,
  version 6.12 (December 11, 2026), §2.6.2, equation (2.8) and parameters on p. 113, amplitude
  on p. 114 and the frequency derivative and its zero at the boundary frequency on p. 116,
  following Figure 2.8 on p. 115)][lebl2026diffyqs] (not read; unverified)
-/

public section

namespace PhyslibExt.Mechanics.OscillatorResponse

/-! ## A. The amplitude of a harmonic signal -/

-- The largest absolute value of `A cos (Ω t) + B sin (Ω t)` over all times is `√(A ^ 2 + B ^ 2)`;
-- for `Ω ≠ 0` it is attained at the time whose phase is the argument of `A + B i`.
private theorem iSup_abs_cos_add_sin {A B Ω : ℝ} (h : Ω ≠ 0 ∨ B = 0) :
    ⨆ t, |A * Real.cos (Ω * t) + B * Real.sin (Ω * t)| = Real.sqrt (A ^ 2 + B ^ 2) := by
  have hb : ∀ x : ℝ, |A * Real.cos x + B * Real.sin x| ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
    intro x
    apply Real.abs_le_sqrt
    have h1 : (A * Real.cos x + B * Real.sin x) ^ 2 + (A * Real.sin x - B * Real.cos x) ^ 2 =
        (A ^ 2 + B ^ 2) * (Real.cos x ^ 2 + Real.sin x ^ 2) := by ring
    rw [Real.cos_sq_add_sin_sq, mul_one] at h1
    nlinarith [sq_nonneg (A * Real.sin x - B * Real.cos x)]
  have hatt : ∃ t, |A * Real.cos (Ω * t) + B * Real.sin (Ω * t)| = Real.sqrt (A ^ 2 + B ^ 2) := by
    rcases h with hΩ | hB
    · by_cases hz : (⟨A, B⟩ : ℂ) = 0
      · have hA : A = 0 := congrArg Complex.re hz
        have hB : B = 0 := congrArg Complex.im hz
        exact ⟨0, by simp [hA, hB]⟩
      · refine ⟨Complex.arg ⟨A, B⟩ / Ω, ?_⟩
        rw [mul_div_cancel₀ _ hΩ, Complex.cos_arg hz, Complex.sin_arg]
        have hn : ‖(⟨A, B⟩ : ℂ)‖ = Real.sqrt (A ^ 2 + B ^ 2) := by
          rw [Complex.norm_def, Complex.normSq_mk]
          ring_nf
        have hpos : 0 < Real.sqrt (A ^ 2 + B ^ 2) := by
          rw [← hn]
          exact norm_pos_iff.2 hz
        rw [hn]
        have hsq : Real.sqrt (A ^ 2 + B ^ 2) ^ 2 = A ^ 2 + B ^ 2 :=
          Real.sq_sqrt (by positivity)
        have : A * (A / Real.sqrt (A ^ 2 + B ^ 2)) + B * (B / Real.sqrt (A ^ 2 + B ^ 2)) =
            Real.sqrt (A ^ 2 + B ^ 2) := by
          field_simp
          linarith
        rw [this, abs_of_pos hpos]
    · exact ⟨0, by simp [hB, Real.sqrt_sq_eq_abs]⟩
  obtain ⟨t₀, ht₀⟩ := hatt
  exact IsGreatest.csSup_eq ⟨⟨t₀, ht₀⟩, by rintro _ ⟨t, rfl⟩; exact hb (Ω * t)⟩

/-! ## B. The frequency derivative -/

/-- **Frequency derivative of the steady displacement amplitude.** Fix $m, k, c, F_0 > 0$ in the
driven oscillator $m x'' + c x' + k x = F_0 \cos(\omega t)$. Write $p = c/(2m)$ for its damping
rate and $\omega_0 = \sqrt{k/m}$ for its natural angular frequency, and let $C(\omega)$ be the
displacement amplitude of its steady response, the largest value over all times $t$ of
$|A \cos(\omega t) + B \sin(\omega t)|$, where $A = F_0 (k - m\omega^2)/D$, $B = F_0 c\omega/D$ and
$D = (k - m\omega^2)^2 + (c\omega)^2$, which is positive. On the amplitude curve for
$\omega \ge 0$, with the derivative at zero taken from the right,

$$C'(\omega) = \frac{-2F_0\omega\,(2p^2+\omega^2-\omega_0^2)}
{m\bigl((2p\omega)^2+(\omega_0^2-\omega^2)^2\bigr)^{3/2}}.$$

The formula holds as a two-sided derivative at every real $\omega$, which contains the
statement on $\omega \ge 0$, including the right derivative at $\omega = 0$, where both sides are
$0$.

Source: Derived here from the repository page [Frequency derivative of the steady displacement
amplitude](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Physics/classical-mechanics/particles-and-oscillations/practical-resonance/frequency-derivative-of-the-amplitude.md),
which credits [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (ed. 6,
version 6.12 (December 11, 2026), §2.6.2, equation (2.8) and parameters on p. 113, amplitude on
p. 114 and the frequency derivative and its zero at the boundary frequency on p. 116, following
Figure 2.8 on p. 115)][lebl2026diffyqs] (not read; unverified). -/
lemma hasFDerivAt_amplitude_particularResponse {m c k F₀ : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hk : 0 < k) (hF : 0 < F₀) (ω : ℝ) :
    HasFDerivAt (fun Ω => ⨆ t, |particularResponse m c k F₀ Ω t|)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (-2 * F₀ * ω * (2 * atlasDamping m c ^ 2 + ω ^ 2 - atlasNaturalFrequency m k ^ 2) /
          (m * ((2 * atlasDamping m c * ω) ^ 2 +
            (atlasNaturalFrequency m k ^ 2 - ω ^ 2) ^ 2) ^ (3 / 2 : ℝ))))
      ω := by
  set p := atlasDamping m c with hp
  set w₀ := atlasNaturalFrequency m k with hw₀
  have hw₀sq : w₀ ^ 2 = k / m := Real.sq_sqrt (div_nonneg hk.le hm.le)
  have hpc : p = c / (2 * m) := rfl
  -- The steady-state denominator is positive, by the nonvanishing criterion with `c > 0`.
  have hD : ∀ Ω, 0 < steadyStateDenominator m c k Ω := fun Ω =>
    lt_of_le_of_ne (by unfold steadyStateDenominator; positivity)
      (Ne.symm ((steadyStateDenominator_ne_zero_iff hk Ω).2 fun h => hc.ne' h.1))
  set u : ℝ → ℝ := fun Ω => (2 * p * Ω) ^ 2 + (w₀ ^ 2 - Ω ^ 2) ^ 2 with hu
  have hu_eq : ∀ Ω, u Ω = steadyStateDenominator m c k Ω / m ^ 2 := by
    intro Ω
    simp only [hu, hpc, steadyStateDenominator, hw₀sq]
    field_simp
    ring
  have hu_pos : ∀ Ω, 0 < u Ω := fun Ω => by
    rw [hu_eq]
    exact div_pos (hD Ω) (by positivity)
  -- The amplitude, through the amplitude of the steady-state coefficients.
  have hamp : ∀ Ω, ⨆ t, |particularResponse m c k F₀ Ω t| = F₀ / m * u Ω ^ (-1 / 2 : ℝ) := by
    intro Ω
    have hB : Ω ≠ 0 ∨ steadyStateSin m c k F₀ Ω = 0 := by
      by_cases hΩ : Ω = 0
      · right
        simp [steadyStateSin, hΩ]
      · exact Or.inl hΩ
    simp only [particularResponse]
    rw [iSup_abs_cos_add_sin hB]
    have hD' : 0 < (w₀ ^ 2 - Ω ^ 2) ^ 2 + (2 * p * Ω) ^ 2 := by
      have := hu_pos Ω
      simp only [hu] at this
      linarith
    have key := EarthScience.damped_oscillator_amplitude (F := F₀ / m) (γ := p) (ω₀ := w₀)
      (ω := Ω) hD'
    have hA : steadyStateCos m c k F₀ Ω =
        F₀ / m * (w₀ ^ 2 - Ω ^ 2) / ((w₀ ^ 2 - Ω ^ 2) ^ 2 + (2 * p * Ω) ^ 2) := by
      have h1 := hD Ω
      simp only [steadyStateCos, steadyStateDenominator, hw₀sq, hpc] at h1 ⊢
      field_simp
    have hB' : steadyStateSin m c k F₀ Ω =
        F₀ / m * (2 * p * Ω) / ((w₀ ^ 2 - Ω ^ 2) ^ 2 + (2 * p * Ω) ^ 2) := by
      have h1 := hD Ω
      simp only [steadyStateSin, steadyStateDenominator, hw₀sq, hpc] at h1 ⊢
      field_simp
    rw [hA, hB', key, abs_of_pos (div_pos hF hm), Real.sqrt_eq_rpow, div_eq_mul_inv,
      ← Real.rpow_neg (le_of_lt hD')]
    congr 2
    · simp only [hu]
      ring
    · norm_num
  -- The derivative of `(F₀ / m) u ^ (-1 / 2)`, by the power law and the chain rule.
  have hu_deriv : HasDerivAt u (4 * ω * (2 * p ^ 2 + ω ^ 2 - w₀ ^ 2)) ω := by
    have h1 : HasDerivAt (fun Ω : ℝ => 2 * p * Ω) (2 * p) ω := by
      simpa using (hasDerivAt_id ω).const_mul (2 * p)
    have h2 : HasDerivAt (fun Ω : ℝ => w₀ ^ 2 - Ω ^ 2) (-(2 * ω)) ω := by
      simpa using ((hasDerivAt_id ω).pow 2).const_sub (w₀ ^ 2)
    refine ((h1.pow 2).add (h2.pow 2)).congr_deriv ?_
    norm_num
    ring
  have hpow := (ScalarCalculus.hasDerivAt_and_integral_powerLaw (-1 / 2 : ℝ)).1 (u ω)
    (hu_pos ω)
  have hcomp := HasDerivAt.comp ω hpow hu_deriv
  have hfin : HasDerivAt (fun Ω => F₀ / m * u Ω ^ (-1 / 2 : ℝ))
      (-2 * F₀ * ω * (2 * p ^ 2 + ω ^ 2 - w₀ ^ 2) /
        (m * ((2 * p * ω) ^ 2 + (w₀ ^ 2 - ω ^ 2) ^ 2) ^ (3 / 2 : ℝ))) ω := by
    refine (hcomp.const_mul (F₀ / m)).congr_deriv ?_
    have hup := hu_pos ω
    have h32 : u ω ^ ((-1 / 2 : ℝ) - 1) = (u ω ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hup.le]
      norm_num
    have hu3 : 0 < u ω ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hup _
    change _ = -2 * F₀ * ω * (2 * p ^ 2 + ω ^ 2 - w₀ ^ 2) / (m * u ω ^ (3 / 2 : ℝ))
    rw [h32]
    field_simp
    ring
  rw [show (fun Ω => ⨆ t, |particularResponse m c k F₀ Ω t|) =
      fun Ω => F₀ / m * u Ω ^ (-1 / 2 : ℝ) from funext hamp]
  exact hfin.hasFDerivAt

end PhyslibExt.Mechanics.OscillatorResponse
