/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.Causality.MissingData.GaussianSelection
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Statistics.WeightedGaussianObservation

/-!
# Bias from truncating or discarding negative heritability estimates

## References

* [D. Steinsaltz, A. Dahl and K. W. Wachter, *On Negative Heritability and Negative Estimates of
  Heritability* (Equation (5) and the two paragraphs that follow)][steinsaltz2020negative].
-/

namespace WantedExt.Biology.HeritabilityBiasWanted

open MeasureTheory ProbabilityTheory

@[expose] public section

/-- **Bias of a normal estimate truncated at zero.** For real `ψ` and `σ`, with `X` standard normal,
`E[max (ψ + σ X) 0] − ψ`. -/
noncomputable def truncationBias (ψ σ : ℝ) : ℝ :=
  (∫ x : ℝ, max (ψ + σ * x) 0 ∂gaussianReal 0 1) - ψ

/-- **Bias of a normal estimate conditioned to be nonnegative.** For real `ψ` and `σ`, with `X`
standard normal, the mean of `ψ + σ X` conditioned on the event `0 ≤ ψ + σ X`, minus `ψ`. When that
event has probability zero (`σ = 0` and `ψ < 0`), the conditioned measure is zero and the value is
`-ψ`. -/
noncomputable def discardingBias (ψ σ : ℝ) : ℝ :=
  (∫ x : ℝ, (ψ + σ * x)
    ∂cond (gaussianReal 0 1) {x : ℝ | 0 ≤ ψ + σ * x}) - ψ

end

open MathlibExt.Probability.Causality.MissingData
open Filter Set
open scoped Topology

local notation "γ" => gaussianReal 0 1
local notation "φ₀" => gaussianPDFReal 0 1
local notation "Φ₀" => cdf γ

-- The threshold probability and the unnormalized first moment on the selected half-line.
private lemma selected_moments (a : ℝ) (hΦ : 0 < Φ₀ a) :
    (γ).real (Ici (-a)) = Φ₀ a ∧ (∫ x in Ici (-a), x ∂γ) = φ₀ a := by
  have law : HasLaw (id : ℝ → ℝ) γ γ := HasLaw.id
  have mass : (γ).real (Ici (-a)) = Φ₀ a := measureReal_selection_eq_cdf law
  refine ⟨mass, ?_⟩
  have moment := integral_cond_selectionError_eq (c := a) law measurable_id
  change (∫ x, x ∂cond γ (Ici (-a))) = φ₀ a / Φ₀ a at moment
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, mass,
    smul_eq_mul, div_eq_inv_mul] at moment
  exact mul_left_cancel₀ (inv_ne_zero hΦ.ne') moment

-- Truncation integrates the affine estimate on the selected set; discarding divides that
-- same integral by the selection probability before subtracting the mean.
private lemma bias_formulas (ψ σ a : ℝ) (hσ : 0 < σ) (ha : a * σ = ψ) (hΦ : 0 < Φ₀ a) :
    truncationBias ψ σ = -ψ * Φ₀ (-a) + σ * φ₀ a ∧
      (γ).real {x : ℝ | 0 ≤ ψ + σ * x} = Φ₀ a ∧ discardingBias ψ σ = σ * φ₀ a / Φ₀ a := by
  let s := {x : ℝ | 0 ≤ ψ + σ * x}
  have hs : s = Ici (-a) := by
    ext x
    change 0 ≤ ψ + σ * x ↔ -a ≤ x
    rw [← ha, show a * σ + σ * x = σ * (a + x) by ring, mul_nonneg_iff_of_pos_left hσ]
    constructor <;> intro h <;> linarith
  obtain ⟨mass, moment⟩ := selected_moments a hΦ
  rw [← hs] at mass moment
  have hid : Integrable (fun x : ℝ => x) γ := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hI : (∫ x in s, (ψ + σ * x) ∂γ) = Φ₀ a * ψ + σ * φ₀ a := by
    rw [integral_add (integrable_const _) (hid.restrict.const_mul σ), setIntegral_const,
      smul_eq_mul, integral_const_mul, mass, moment]
  have hmax : (fun x => max (ψ + σ * x) 0) = s.indicator (fun x => ψ + σ * x) := by
    funext x
    by_cases h : 0 ≤ ψ + σ * x <;> simp [s, Set.indicator, max_def', h]
  refine ⟨?_, mass, ?_⟩
  · rw [truncationBias, hmax, integral_indicator (hs ▸ measurableSet_Ici), hI, cdf_gaussianReal_neg]
    ring
  · change (∫ x, (ψ + σ * x) ∂cond γ s) - ψ = _
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
      mass, smul_eq_mul, hI]
    field_simp
    ring

-- A function decreasing strictly to zero is positive, not just nonnegative.
private lemma pos_of_deriv_neg_of_tendsto {f : ℝ → ℝ} (hd : ∀ x > 0, deriv f x < 0)
    (hl : Tendsto f atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) : 0 < f a := by
  have hm : StrictAntiOn f (Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun x hx => (differentiableAt_of_deriv_ne_zero (hd x hx).ne).continuousAt.continuousWithinAt)
    (fun x hx => hd x (interior_subset hx))
  have hb : 0 < a + 1 := by linarith
  apply lt_of_le_of_lt _ (hm ha hb (by linarith : a < a + 1))
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop (a + 1)] with x hx
  exact hm.antitoneOn hb (hb.trans_le hx) hx

-- The first remainder in the normal tail expansion is φ(x)/x - Φ(-x).
-- Both this remainder and its gap from φ(x)/x³ decrease to zero.
private lemma normal_tail_remainder {a : ℝ} (ha : 0 < a) :
    0 < φ₀ a / a - Φ₀ (-a) ∧ φ₀ a / a - Φ₀ (-a) < φ₀ a / a ^ 3 := by
  let R (x : ℝ) := φ₀ x / x - Φ₀ (-x)
  have dφ (x : ℝ) : HasDerivAt φ₀ (-x * φ₀ x) x := by
    simpa using hasDerivAt_gaussianPDFReal_argument 0 1 x
  have dQ (x : ℝ) : HasDerivAt (fun t => Φ₀ (-t)) (-φ₀ x) x := by
    simpa [Function.comp_def, gaussianPDFReal] using
      (hasDerivAt_stdNormal_cdf (-x)).comp x (hasDerivAt_neg' x)
  have dR (x : ℝ) (hx : 0 < x) : HasDerivAt R (-(φ₀ x / x ^ 2)) x := by
    convert ((dφ x).fun_div (hasDerivAt_id' x) hx.ne').sub (dQ x) using 1
    field_simp
    ring
  have lφ : Tendsto φ₀ atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    rw [gaussianPDFReal_def]
    simpa only [Function.comp_def, NNReal.coe_one, mul_one, sub_zero, neg_div, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have lQ : Tendsto (fun x : ℝ => Φ₀ (-x)) atTop (𝓝 0) :=
    (tendsto_cdf_atBot γ).comp tendsto_neg_atTop_atBot
  have lR : Tendsto R atTop (𝓝 0) := by
    simpa [R] using (lφ.div_atTop tendsto_id).sub lQ
  have hφ (x : ℝ) := gaussianPDFReal_pos 0 1 x one_ne_zero
  refine ⟨pos_of_deriv_neg_of_tendsto (f := R) (fun x hx => ?_) lR ha, ?_⟩
  · rw [(dR x hx).deriv]
    exact neg_lt_zero.mpr (div_pos (hφ x) (sq_pos_of_pos hx))
  · apply sub_pos.mp
    apply pos_of_deriv_neg_of_tendsto (f := fun x => φ₀ x / x ^ 3 - R x) _ _ ha
    · intro x hx
      have hd : HasDerivAt (fun t => φ₀ t / t ^ 3 - R t) (-(3 * φ₀ x / x ^ 4)) x := by
        convert ((dφ x).fun_div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx.ne')).sub (dR x hx) using 1
        field_simp
        ring
      rw [hd.deriv]
      exact neg_lt_zero.mpr (div_pos (mul_pos (by norm_num) (hφ x)) (pow_pos hx _))
    · simpa using (lφ.div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))).sub lR

-- Multiplying the dimensionless tail remainder by ψ restores the scale of the estimate.
private lemma truncation_bounds {ψ σ : ℝ} (hψ : 0 < ψ) (hσ : 0 < σ)
    (hT : truncationBias ψ σ = -ψ * Φ₀ (-(ψ / σ)) + σ * φ₀ (ψ / σ)) :
    0 < truncationBias ψ σ ∧ truncationBias ψ σ ≤
      σ ^ 3 / (Real.sqrt (2 * Real.pi) * ψ ^ 2) * Real.exp (-(ψ ^ 2) / (2 * σ ^ 2)) := by
  let a := ψ / σ
  have ha : 0 < a := div_pos hψ hσ
  obtain ⟨hpos, hlt⟩ := normal_tail_remainder ha
  have heq : truncationBias ψ σ = ψ * (φ₀ a / a - Φ₀ (-a)) := by
    rw [hT]
    change -ψ * Φ₀ (-a) + σ * φ₀ a = _
    have hscale : a * σ = ψ := div_mul_cancel₀ _ hσ.ne'
    rw [← hscale]
    field_simp
    ring
  rw [heq]
  refine ⟨mul_pos hψ hpos, (mul_le_mul_of_nonneg_left hlt.le hψ.le).trans_eq ?_⟩
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [show -(a ^ 2) / 2 = -(ψ ^ 2) / (2 * σ ^ 2) by dsimp [a]; field_simp]
  dsimp [a]
  field_simp

/-- **Bias from truncating or discarding negative estimates.** Let `ψ ≥ 0` and `σ > 0`, let `X` be
standard normal, and write `a = ψ / σ`, `Φ` for the standard normal CDF and `φ` for its density.
* `truncationBias ψ σ = -ψ Φ(-a) + σ φ(a)`.
* If `ψ > 0`, then `0 < truncationBias ψ σ ≤ σ³ / (√(2π) ψ²) · exp(-ψ² / (2σ²))`.
* If `ψ = 0`, then `truncationBias ψ σ = σ / √(2π)`.
* The selection probability `P(0 ≤ ψ + σ X)` is `Φ(a)`.
* `discardingBias ψ σ = σ φ(a) / Φ(a) = (truncationBias ψ σ + ψ Φ(-a)) / Φ(a)`.
* If `ψ = 0`, then `discardingBias ψ σ = 2σ / √(2π) = 2 · truncationBias ψ σ`.
* If `ψ > 0`, then `truncationBias ψ σ / Φ(a) < discardingBias ψ σ`.

Source: D. Steinsaltz, A. Dahl and K. W. Wachter, "On negative heritability and negative
estimates of heritability", Genetics 215 (2020), 343–357, section "Bias from rejecting
negative heritability estimates", https://doi.org/10.1534/genetics.120.303161. Equation (5) and
the two paragraphs after it give, for an approximately normal estimate, the truncation formula,
its positivity and bound for `ψ > 0`, the selection probability `Φ(ψ / σ)` and the doubling of
the bias at `ψ = 0`. The exact value at zero, the inverse-Mills formula, the identity with
`ψ Φ(-a)` and the strict comparison are derived here. -/
public theorem heritability_bias_truncation_discarding (ψ σ : ℝ)
    (hψ : 0 ≤ ψ) (hσ : 0 < σ) :
    let a := ψ / σ
    let Φ := cdf (gaussianReal 0 1)
    let φ := gaussianPDFReal 0 1
    truncationBias ψ σ = -ψ * Φ (-a) + σ * φ a ∧
      (0 < ψ →
        0 < truncationBias ψ σ ∧
          truncationBias ψ σ ≤
            σ ^ 3 / (Real.sqrt (2 * Real.pi) * ψ ^ 2) *
              Real.exp (-(ψ ^ 2) / (2 * σ ^ 2))) ∧
      (ψ = 0 → truncationBias ψ σ = σ / Real.sqrt (2 * Real.pi)) ∧
      (gaussianReal 0 1).real {x : ℝ | 0 ≤ ψ + σ * x} = Φ a ∧
      discardingBias ψ σ = σ * φ a / Φ a ∧
      discardingBias ψ σ = (truncationBias ψ σ + ψ * Φ (-a)) / Φ a ∧
      (ψ = 0 →
        discardingBias ψ σ = 2 * σ / Real.sqrt (2 * Real.pi) ∧
          discardingBias ψ σ = 2 * truncationBias ψ σ) ∧
      (0 < ψ → truncationBias ψ σ / Φ a < discardingBias ψ σ) := by
  let a := ψ / σ
  have hΦ : 0 < Φ₀ a := by
    have h := monotone_cdf γ (show 0 ≤ a from div_nonneg hψ hσ.le)
    rw [cdf_gaussianReal_zero] at h
    linarith
  obtain ⟨hT, hsel, hD⟩ := bias_formulas ψ σ a hσ (div_mul_cancel₀ _ hσ.ne') hΦ
  have d0 : φ₀ 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by simp [gaussianPDFReal]
  have t0 (hz : ψ = 0) : truncationBias ψ σ = σ / Real.sqrt (2 * Real.pi) := by
    rw [hT, show a = 0 by simp [a, hz], hz, d0]
    simp [div_eq_mul_inv]
  have hrel : discardingBias ψ σ = (truncationBias ψ σ + ψ * Φ₀ (-a)) / Φ₀ a := by
    rw [hT, hD]
    ring
  refine ⟨hT, fun hp => truncation_bounds hp hσ hT, t0, hsel, hD, hrel, ?_, ?_⟩
  · intro hz
    have hd0 : discardingBias ψ σ = 2 * σ / Real.sqrt (2 * Real.pi) := by
      rw [hD, show a = 0 by simp [a, hz], d0, cdf_gaussianReal_zero]
      ring
    exact ⟨hd0, by rw [hd0, t0 hz]; ring⟩
  · intro hp
    have htail : 0 < Φ₀ (-a) := (cdf_nonneg γ (-a - 1)).trans_lt
      (strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith : -a - 1 < -a))
    rw [hrel]
    exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (mul_pos hp htail)) hΦ

end WantedExt.Biology.HeritabilityBiasWanted
