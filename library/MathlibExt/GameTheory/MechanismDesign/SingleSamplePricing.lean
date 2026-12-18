/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.ThresholdChordPricing
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod

/-! # Pricing at a single sample

One buyer has a value `V` drawn from a law `μ` on `[0, ∞)`. The seller knows nothing about
`μ` but sees one independent sample `S` from the same law, and posts the price `S`; the buyer
accepts when `S ≤ V`. The realized receipt is `anonymousReceipt S (fun _ : Unit => V)`, the
posted-price receipt for a one-buyer population, and its expectation is the integral against
`μ.prod μ`.

**Theorem** (`half_le_singleSampleRevenue`). If `μ` is a probability law on `[0, ∞)` that is
regular, in the sense that its raw revenue curve `q ↦ q * quantilePrice μ q` is concave on
`(0, 1]` (`IsRegular`), then for every price `p` the expected receipt of the sample price is at
least half the expected receipt `p * acceptProb μ p` of the fixed price `p`; hence at least half
the supremum of fixed-price revenues (`half_sSup_le_singleSampleRevenue`). No density, bounded
support, continuity or finite mean is assumed; atoms are allowed and a tie sells. The supremum
need not be attained: for the law with `P[V ≥ p] = 1 / (1 + p)` on `[0, ∞)`, whose raw revenue
curve is `1 - q`, the price `p ≥ 0` earns `p / (1 + p) < 1` while the supremum is `1`.

Both hypotheses matter. On the nonnegative but irregular law with value `4` with probability
`1/4` and `0` otherwise, the price `4` earns `1` while the sample price earns
`4 * (1/4)^2 = 1/4`. On the point mass at `-1`, which is regular but not nonnegative, the tie
sells at a loss: the sample price earns `-1`, while the price `0` earns `0` and the area under
the revenue curve `q ↦ -q` is `-1/2`. The tests check these three laws.

The proof couples the law with the uniform law on `(0, 1]` through the upper quantile price:
`quantilePrice μ` pushes `volume.restrict (Ioc 0 1)` forward to `μ`
(`map_quantilePrice_restrict_Ioc`). The sample price at quantile `u` sells with probability at
least `u`, so the expected receipt is at least the area `∫ R` under the revenue curve
(`integral_revenueCurve_le_singleSampleRevenue`). By concavity that area is at least half of
every value `R q` (`revenueCurve_le_two_mul_integral`), the triangle under the curve, and
`p * acceptProb μ p ≤ R (acceptProb μ p)`.

A fixed price that does not read the sample has no such guarantee, even over regular laws on
`[0, ∞)`: for every price `p` there is a positive point mass at which `p` earns less than half
the monopoly revenue (`exists_dirac_fixedPrice_lt`, `not_exists_fixedPrice_half`). A positive
price earns nothing at a point mass below it (`integral_anonymousReceipt_dirac`); a negative
price sells to every positive point mass, at a loss. The order of the quantifiers matters: for
each law the benchmark is the supremum of the fixed-price revenues, but no single price earns
half of it for every law.

## Source

P. Dhangwatnotai, T. Roughgarden and Q. Yan, “Revenue maximization with a single sample”,
*Games and Economic Behavior* 91 (2015), 318–333; this extends the `t = 0` case of Lemma 3.6
(numbering of the authors' version). There the law is regular with a density on a support
`[0, h]` and the revenue curve is `q * F⁻¹(1 - q)`; here the law is any probability law on
`[0, ∞)` with a concave raw revenue curve, so atoms and unbounded support are allowed.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- Posting the price `s` to a single buyer with value `v`: the receipt is `s` when `s ≤ v`. -/
theorem anonymousReceipt_unit (s v : ℝ) :
    anonymousReceipt s (fun _ : Unit => v) = if s ≤ v then s else 0 := by
  simp [anonymousReceipt]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **Expected receipt of a fixed price** to one buyer: `p * acceptProb μ p`. -/
theorem integral_anonymousReceipt_unit (p : ℝ) :
    ∫ v, anonymousReceipt p (fun _ : Unit => v) ∂μ = p * acceptProb μ p := by
  have h : (fun v => anonymousReceipt p (fun _ : Unit => v)) = (Ici p).indicator fun _ => p := by
    funext v
    rw [anonymousReceipt_unit]
    by_cases hv : p ≤ v <;> simp [hv]
  rw [h, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, acceptProb, mul_comm]

/-- For a probability law, a price accepted with probability at least a positive `q` is at most
the price of `q`. -/
theorem le_quantilePrice_of_le_acceptProb {q v : ℝ} (hq : 0 < q) (h : q ≤ acceptProb μ v) :
    v ≤ quantilePrice μ q :=
  le_csSup (bddAbove_setOf_le_acceptProb hq) h

/-- **The quantile price is antitone on `(0, 1]`** for a probability law on `[0, ∞)`. -/
theorem antitoneOn_quantilePrice (h0 : μ (Iio 0) = 0) :
    AntitoneOn (quantilePrice μ) (Ioc 0 1) := by
  intro q hq q' hq' hqq'
  refine csSup_le ⟨0, zero_mem_setOf_le_acceptProb h0 hq'.2⟩ fun v hv => ?_
  exact le_quantilePrice_of_le_acceptProb hq.1 (hqq'.trans hv)

/-- **The revenue of every price is bounded** for a regular probability law on `[0, ∞)`:
`s * acceptProb μ s` is at most the price of the median quantile, `quantilePrice μ (1 / 2)`. -/
theorem mul_acceptProb_le (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) (s : ℝ) :
    s * acceptProb μ s ≤ quantilePrice μ (1 / 2) := by
  set B := quantilePrice μ (1 / 2)
  set t := acceptProb μ s
  have hB : 0 ≤ B := quantilePrice_nonneg h0 (by norm_num) (by norm_num)
  have ht0 : 0 ≤ t := acceptProb_nonneg s
  have ht1 : t ≤ 1 := acceptProb_le_one s
  rcases le_or_gt s 0 with hs | hs
  · nlinarith
  rcases le_or_gt (1 / 2) t with hth | hth
  · have : s ≤ B := le_quantilePrice_of_le_acceptProb (by norm_num) hth
    nlinarith
  rcases eq_or_lt_of_le ht0 with ht | ht
  · rw [← ht, mul_zero]
    exact hB
  have hsG : s ≤ quantilePrice μ t := le_quantilePrice_of_le_acceptProb ht le_rfl
  have hG1 : 0 ≤ quantilePrice μ 1 := quantilePrice_nonneg h0 one_pos le_rfl
  have h1t : 0 < 1 - t := by linarith
  have h1t' : 1 - t ≠ 0 := h1t.ne'
  have ha : 0 ≤ 1 / (2 * (1 - t)) := by
    have : 0 < 1 - t := by linarith
    positivity
  have hb : 0 ≤ (1 - 2 * t) / (2 * (1 - t)) := by
    have : 0 < 1 - t := by linarith
    apply div_nonneg <;> linarith
  have hab : 1 / (2 * (1 - t)) + (1 - 2 * t) / (2 * (1 - t)) = 1 := by
    field_simp
    ring
  have hc := hreg.2 (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩)
    (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨one_pos, le_rfl⟩) ha hb hab
  have hpt : (1 / (2 * (1 - t))) • t + ((1 - 2 * t) / (2 * (1 - t))) • (1 : ℝ) = 1 / 2 := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hpt] at hc
  simp only [revenueCurve, smul_eq_mul, one_mul] at hc
  have key : t * quantilePrice μ t ≤ (1 - t) * B := by
    have hb' : 0 ≤ (1 - 2 * t) / (2 * (1 - t)) * quantilePrice μ 1 := mul_nonneg hb hG1
    have h2 : 1 / (2 * (1 - t)) * (t * quantilePrice μ t) ≤ 1 / 2 * B := by linarith
    have h3 : t * quantilePrice μ t =
        2 * (1 - t) * (1 / (2 * (1 - t)) * (t * quantilePrice μ t)) := by
      field_simp
    rw [h3]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsG ht.le]

section Coupling

private instance : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

theorem aemeasurable_quantilePrice (h0 : μ (Iio 0) = 0) :
    AEMeasurable (quantilePrice μ) (volume.restrict (Ioc (0 : ℝ) 1)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc (antitoneOn_quantilePrice h0)

/-- For a probability law on `[0, ∞)` and a quantile `q ∈ (0, 1]`, the price of `q` is at least
`v` exactly when `v` is accepted with probability at least `q`. Nonnegative support matters at
`q = 1`: for a law unbounded below, no finite price need be accepted with probability one. -/
theorem le_quantilePrice_iff (h0 : μ (Iio 0) = 0) {q v : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    v ≤ quantilePrice μ q ↔ q ≤ acceptProb μ v :=
  ⟨fun h => (le_acceptProb_quantilePrice h0 hq.2).trans (acceptProb_antitone h),
    le_quantilePrice_of_le_acceptProb hq.1⟩

/-- **Inverse transform sampling with the upper quantile price.** For a probability law `μ` on
`[0, ∞)`, the price-at-quantile map pushes the uniform law on `(0, 1]` forward to `μ`. -/
theorem map_quantilePrice_restrict_Ioc (h0 : μ (Iio 0) = 0) :
    (volume.restrict (Ioc (0 : ℝ) 1)).map (quantilePrice μ) = μ := by
  have hG := aemeasurable_quantilePrice h0
  refine Measure.ext_of_Ici _ _ fun v => ?_
  rw [Measure.map_apply_of_aemeasurable hG measurableSet_Ici,
    Measure.restrict_apply' measurableSet_Ioc]
  have hset : quantilePrice μ ⁻¹' Ici v ∩ Ioc 0 1 = Ioc 0 (acceptProb μ v) := by
    ext q
    simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc]
    constructor
    · rintro ⟨h, hq0, hq1⟩
      exact ⟨hq0, (le_quantilePrice_iff h0 ⟨hq0, hq1⟩).1 h⟩
    · rintro ⟨hq0, hq⟩
      have hq1 : q ≤ 1 := hq.trans (acceptProb_le_one v)
      exact ⟨(le_quantilePrice_iff h0 ⟨hq0, hq1⟩).2 hq, hq0, hq1⟩
  rw [hset, Real.volume_Ioc, sub_zero, acceptProb, ofReal_measureReal]

end Coupling

section Expectation

omit [IsProbabilityMeasure μ] in
/-- A measure with no mass below `0` gives almost every value nonnegative. -/
theorem ae_nonneg_of_measure_Iio_zero (h0 : μ (Iio 0) = 0) : ∀ᵐ s ∂μ, 0 ≤ s := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by
    ext a
    simp
  rw [this]
  exact h0

theorem measurable_mul_acceptProb : Measurable fun s : ℝ => s * acceptProb μ s :=
  measurable_id.mul (acceptProb_antitone (μ := μ)).measurable

/-- **The sample-price receipt is measurable** as a function of the pair (sample, value). -/
theorem measurable_anonymousReceipt_pair :
    Measurable fun x : ℝ × ℝ => anonymousReceipt x.1 (fun _ : Unit => x.2) := by
  simp_rw [anonymousReceipt_unit]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_fst
    measurable_const

/-- **The sample-price receipt is integrable** for independent draws from a regular probability
law on `[0, ∞)`, although the law need not have a finite mean. -/
theorem integrable_anonymousReceipt_pair (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) :
    Integrable (fun x : ℝ × ℝ => anonymousReceipt x.1 (fun _ : Unit => x.2)) (μ.prod μ) := by
  refine (integrable_prod_iff measurable_anonymousReceipt_pair.aestronglyMeasurable).2
    ⟨ae_of_all _ fun s => ?_, ?_⟩
  · have h : (fun v => anonymousReceipt s (fun _ : Unit => v)) =
        (Ici s).indicator fun _ => s := by
      funext v
      rw [anonymousReceipt_unit]
      by_cases hv : s ≤ v <;> simp [hv]
    simp only
    rw [h]
    exact (integrable_const s).indicator measurableSet_Ici
  · have hnorm : ∀ s : ℝ,
        ∫ v, ‖anonymousReceipt s (fun _ : Unit => v)‖ ∂μ = |s| * acceptProb μ s := by
      intro s
      have h : (fun v => ‖anonymousReceipt s (fun _ : Unit => v)‖) =
          (Ici s).indicator fun _ => |s| := by
        funext v
        rw [anonymousReceipt_unit]
        by_cases hv : s ≤ v <;> simp [hv]
      rw [h, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, acceptProb, mul_comm]
    simp_rw [hnorm]
    have hm : Measurable fun s : ℝ => |s| * acceptProb μ s :=
      continuous_abs.measurable.mul (acceptProb_antitone (μ := μ)).measurable
    refine Integrable.of_bound hm.aestronglyMeasurable (quantilePrice μ (1 / 2)) ?_
    filter_upwards [ae_nonneg_of_measure_Iio_zero h0] with s hs
    rw [abs_of_nonneg hs, Real.norm_of_nonneg (mul_nonneg hs (acceptProb_nonneg s))]
    exact mul_acceptProb_le h0 hreg s

/-- **Expected receipt of the sample price.** For independent draws from a regular probability
law `μ` on `[0, ∞)`, the expected receipt is `∫ s * acceptProb μ s ∂μ`. -/
theorem integral_anonymousReceipt_pair (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) :
    ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂μ.prod μ = ∫ s, s * acceptProb μ s ∂μ := by
  rw [integral_prod _ (integrable_anonymousReceipt_pair h0 hreg)]
  simp_rw [integral_anonymousReceipt_unit]

/-- **The revenue curve is nonnegative on `(0, 1]`** for a probability law on `[0, ∞)`. For the
point mass at `-1` it is `q ↦ -q`. -/
theorem revenueCurve_nonneg_of_mem_Ioc (h0 : μ (Iio 0) = 0) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    0 ≤ revenueCurve μ q :=
  mul_nonneg hq.1.le (quantilePrice_nonneg h0 hq.1 hq.2)

/-- The revenue curve of a regular probability law on `[0, ∞)` is integrable on `(0, 1]`. -/
theorem integrable_revenueCurve (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) :
    Integrable (revenueCurve μ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  refine Integrable.of_bound
    (aemeasurable_id.mul (aemeasurable_quantilePrice h0)).aestronglyMeasurable
    (quantilePrice μ (1 / 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  rw [Real.norm_of_nonneg (revenueCurve_nonneg_of_mem_Ioc h0 hq)]
  have h := mul_le_mul_of_nonneg_left (le_acceptProb_quantilePrice h0 hq.2)
    (quantilePrice_nonneg h0 hq.1 hq.2)
  calc revenueCurve μ q = quantilePrice μ q * q := mul_comm _ _
    _ ≤ quantilePrice μ q * acceptProb μ (quantilePrice μ q) := h
    _ ≤ quantilePrice μ (1 / 2) := mul_acceptProb_le h0 hreg _

/-- **The sample price earns at least the area under the revenue curve.** For independent draws
from a regular probability law on `[0, ∞)`, the expected receipt of the sample price is at least
`∫_{(0, 1]} R`: the sample at quantile `u` is accepted with probability at least `u`. Without
nonnegative support this fails: for the point mass at `-1` the area is `-1/2` and the sample
price earns `-1`. -/
theorem integral_revenueCurve_le_singleSampleRevenue (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) :
    ∫ q in Ioc (0 : ℝ) 1, revenueCurve μ q ≤
      ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂μ.prod μ := by
  have hG := aemeasurable_quantilePrice h0
  rw [integral_anonymousReceipt_pair h0 hreg]
  rw [← (congrArg (fun m => ∫ s, s * acceptProb μ s ∂m) (map_quantilePrice_restrict_Ioc h0)),
    integral_map hG measurable_mul_acceptProb.aestronglyMeasurable]
  have hpt : ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve μ q ≤
      quantilePrice μ q * acceptProb μ (quantilePrice μ q) := fun q hq => by
    rw [revenueCurve, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_acceptProb_quantilePrice h0 hq.2)
      (quantilePrice_nonneg h0 hq.1 hq.2)
  have hbd : ∀ q ∈ Ioc (0 : ℝ) 1, quantilePrice μ q * acceptProb μ (quantilePrice μ q) ≤
      quantilePrice μ (1 / 2) := fun q _ => mul_acceptProb_le h0 hreg _
  have hint2 : Integrable (fun q => quantilePrice μ q * acceptProb μ (quantilePrice μ q))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine Integrable.of_bound
      (measurable_mul_acceptProb.comp_aemeasurable hG).aestronglyMeasurable
      (quantilePrice μ (1 / 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    rw [Real.norm_of_nonneg (mul_nonneg (quantilePrice_nonneg h0 hq.1 hq.2)
      (acceptProb_nonneg _))]
    exact hbd q hq
  refine integral_mono_ae (integrable_revenueCurve h0 hreg) hint2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  exact hpt q hq

end Expectation

section Triangle

/-- Below `q₀` the revenue curve lies above the segment from `0` to `R q₀`. -/
private theorem div_mul_revenueCurve_le (h0 : μ (Iio 0) = 0) {q₀ q : ℝ}
    (hq₀ : q₀ ∈ Ioc (0 : ℝ) 1) (hq : q ∈ Ioc (0 : ℝ) 1) (hqq : q ≤ q₀) :
    q / q₀ * revenueCurve μ q₀ ≤ revenueCurve μ q := by
  have hG := antitoneOn_quantilePrice h0 hq hq₀ hqq
  have : q / q₀ * revenueCurve μ q₀ = q * quantilePrice μ q₀ := by
    rw [revenueCurve]
    field_simp [hq₀.1.ne']
  rw [this, revenueCurve]
  exact mul_le_mul_of_nonneg_left hG hq.1.le

/-- Above `q₀` the revenue curve lies above the chord from `R q₀` to `0`, by concavity. -/
private theorem one_sub_div_mul_revenueCurve_le (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ)
    {q₀ q : ℝ} (hq₀ : q₀ ∈ Ioc (0 : ℝ) 1) (hq₀1 : q₀ < 1) (hq : q ∈ Ioc (0 : ℝ) 1)
    (hqq : q₀ ≤ q) : (1 - q) / (1 - q₀) * revenueCurve μ q₀ ≤ revenueCurve μ q := by
  have h1 : 0 < 1 - q₀ := by linarith
  have ha : 0 ≤ (1 - q) / (1 - q₀) := div_nonneg (by linarith [hq.2]) h1.le
  have hb : 0 ≤ (q - q₀) / (1 - q₀) := div_nonneg (by linarith) h1.le
  have hab : (1 - q) / (1 - q₀) + (q - q₀) / (1 - q₀) = 1 := by
    field_simp [h1.ne']
    ring
  have hc := hreg.2 hq₀ (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨one_pos, le_rfl⟩) ha hb hab
  have hpt : ((1 - q) / (1 - q₀)) • q₀ + ((q - q₀) / (1 - q₀)) • (1 : ℝ) = q := by
    simp only [smul_eq_mul]
    field_simp [h1.ne']
    ring
  rw [hpt] at hc
  simp only [smul_eq_mul] at hc
  have hR1 : 0 ≤ (q - q₀) / (1 - q₀) * revenueCurve μ 1 :=
    mul_nonneg hb (revenueCurve_nonneg_of_mem_Ioc h0 ⟨one_pos, le_rfl⟩)
  linarith

private theorem integral_Ioc_eq (f : ℝ → ℝ) :
    ∫ q in Ioc (0 : ℝ) 1, f q = ∫ q in (0 : ℝ)..1, f q :=
  (intervalIntegral.integral_of_le zero_le_one).symm

/-- **Triangle bound.** For a regular probability law on `[0, ∞)`, every value of the revenue
curve on `(0, 1]` is at most twice the area under it. -/
theorem revenueCurve_le_two_mul_integral (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {q₀ : ℝ}
    (hq₀ : q₀ ∈ Ioc (0 : ℝ) 1) :
    revenueCurve μ q₀ ≤ 2 * ∫ q in Ioc (0 : ℝ) 1, revenueCurve μ q := by
  have hR := integrable_revenueCurve h0 hreg
  rcases eq_or_lt_of_le hq₀.2 with h1 | h1
  · -- `q₀ = 1`: the curve lies above `q * R 1`.
    subst h1
    have hT : Integrable (fun q : ℝ => q * revenueCurve μ 1) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (continuous_id.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hle : ∫ q in Ioc (0 : ℝ) 1, q * revenueCurve μ 1 ≤
        ∫ q in Ioc (0 : ℝ) 1, revenueCurve μ q := by
      refine integral_mono_ae hT hR ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      simpa using div_mul_revenueCurve_le h0 ⟨one_pos, le_rfl⟩ hq hq.2
    have hval : ∫ q in Ioc (0 : ℝ) 1, q * revenueCurve μ 1 = revenueCurve μ 1 / 2 := by
      rw [integral_Ioc_eq, intervalIntegral.integral_mul_const, integral_id]
      ring
    linarith
  · set T : ℝ → ℝ := fun q => min (q / q₀) ((1 - q) / (1 - q₀)) with hTdef
    have h10 : 0 < 1 - q₀ := by linarith
    have hTc : Continuous T := by
      simp only [hTdef]
      fun_prop
    have hTi : Integrable (fun q => T q * revenueCurve μ q₀) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (hTc.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hle : ∫ q in Ioc (0 : ℝ) 1, T q * revenueCurve μ q₀ ≤
        ∫ q in Ioc (0 : ℝ) 1, revenueCurve μ q := by
      refine integral_mono_ae hTi hR ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      have hRq₀ := revenueCurve_nonneg_of_mem_Ioc h0 hq₀
      rcases le_total q q₀ with hqq | hqq
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hRq₀).trans
          (div_mul_revenueCurve_le h0 hq₀ hq hqq)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hRq₀).trans
          (one_sub_div_mul_revenueCurve_le h0 hreg hq₀ h1 hq hqq)
    have hTval : ∫ q in (0 : ℝ)..1, T q = 1 / 2 := by
      have hi : ∀ a b : ℝ, IntervalIntegrable T volume a b := fun a b => hTc.intervalIntegrable a b
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 q₀) (hi q₀ 1)]
      have e1 : ∫ q in (0 : ℝ)..q₀, T q = q₀ / 2 := by
        rw [intervalIntegral.integral_congr (g := fun q => q / q₀) ?_]
        · rw [intervalIntegral.integral_div, integral_id]
          field_simp [hq₀.1.ne']
          ring
        intro q hq
        rw [uIcc_of_le hq₀.1.le] at hq
        simp only [hTdef]
        refine min_eq_left ?_
        rw [div_le_div_iff₀ hq₀.1 h10]
        nlinarith [hq.1, hq.2]
      have e2 : ∫ q in q₀..1, T q = (1 - q₀) / 2 := by
        rw [intervalIntegral.integral_congr (g := fun q => (1 - q) / (1 - q₀)) ?_]
        · rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
            intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const,
            smul_eq_mul]
          field_simp [h10.ne']
          ring
        intro q hq
        rw [uIcc_of_le hq₀.2] at hq
        simp only [hTdef]
        refine min_eq_right ?_
        rw [div_le_div_iff₀ h10 hq₀.1]
        nlinarith [hq.1, hq.2]
      rw [e1, e2]
      ring
    have hval : ∫ q in Ioc (0 : ℝ) 1, T q * revenueCurve μ q₀ = revenueCurve μ q₀ / 2 := by
      rw [integral_Ioc_eq, intervalIntegral.integral_mul_const, hTval]
      ring
    linarith

end Triangle

section Headline

/-- **Single-sample pricing earns half of every fixed price** (extending the `t = 0` case of
Lemma 3.6 of Dhangwatnotai, Roughgarden and Yan to atoms and unbounded support). Let `μ` be a
regular probability law on `[0, ∞)`. Post the price `S` read from one independent sample
`S ∼ μ` to a buyer with value `V ∼ μ`; ties sell. For every price `p`, the expected receipt is at
least half the expected receipt of the fixed price `p`. -/
theorem half_le_singleSampleRevenue (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) (p : ℝ) :
    1 / 2 * ∫ v, anonymousReceipt p (fun _ : Unit => v) ∂μ ≤
      ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂μ.prod μ := by
  rw [integral_anonymousReceipt_unit]
  have harea := integral_revenueCurve_le_singleSampleRevenue h0 hreg
  have hnn : 0 ≤ ∫ q in Ioc (0 : ℝ) 1, revenueCurve μ q :=
    setIntegral_nonneg measurableSet_Ioc fun q hq => revenueCurve_nonneg_of_mem_Ioc h0 hq
  set t := acceptProb μ p
  rcases le_or_gt p 0 with hp | hp
  · nlinarith [acceptProb_nonneg (μ := μ) p]
  rcases eq_or_lt_of_le (acceptProb_nonneg (μ := μ) p) with ht | ht
  · have h' : t = 0 := ht.symm
    rw [h', mul_zero, mul_zero]
    linarith
  have ht1 : t ≤ 1 := acceptProb_le_one p
  have hpG : p ≤ quantilePrice μ t := le_quantilePrice_of_le_acceptProb ht le_rfl
  have hRt : p * t ≤ revenueCurve μ t := by
    rw [revenueCurve, mul_comm]
    exact mul_le_mul_of_nonneg_left hpG ht.le
  have htri := revenueCurve_le_two_mul_integral h0 hreg (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩)
  linarith

/-- **Half the monopoly revenue.** For independent draws from a regular probability law on
`[0, ∞)`, the expected receipt of single-sample pricing is at least half the supremum over all
fixed prices of their expected receipts. The supremum need not be attained by any price.
Regularity is needed: for the law with value `4` with probability `1/4` and `0` otherwise
(nonnegative, not regular) the price `4` earns `1` but the sample price `1/4`. -/
theorem half_sSup_le_singleSampleRevenue (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) :
    1 / 2 * sSup (range fun p : ℝ => ∫ v, anonymousReceipt p (fun _ : Unit => v) ∂μ) ≤
      ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂μ.prod μ := by
  have h : sSup (range fun p : ℝ => ∫ v, anonymousReceipt p (fun _ : Unit => v) ∂μ) ≤
      2 * ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂μ.prod μ := by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    linarith [half_le_singleSampleRevenue h0 hreg p]
  linarith

end Headline

section FixedPrice

/-- **Acceptance at a point mass.** The point mass at `c` accepts the price `p` with probability
`1` if `p ≤ c` and `0` otherwise. -/
theorem acceptProb_dirac (c p : ℝ) :
    acceptProb (Measure.dirac c) p = if p ≤ c then 1 else 0 := by
  by_cases h : p ≤ c <;> simp [acceptProb, measureReal_def, h]

/-- At a point mass at `c`, every quantile in `(0, 1]` has price `c`. -/
theorem quantilePrice_dirac {c q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice (Measure.dirac c) q = c := by
  have : {v | q ≤ acceptProb (Measure.dirac c) v} = Iic c := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_dirac]
    by_cases h : v ≤ c
    · simp [h, hq.2]
    · simp [h, not_le.2 hq.1]
  rw [quantilePrice, this, csSup_Iic]

/-- A point mass is regular: its revenue curve `q ↦ q * c` is linear on `(0, 1]`. -/
theorem isRegular_dirac (c : ℝ) : IsRegular (Measure.dirac c) := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ Ioc (0 : ℝ) 1 := convex_Ioc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy
  simp only [revenueCurve, quantilePrice_dirac hx, quantilePrice_dirac hy,
    quantilePrice_dirac hxy, smul_eq_mul]
  exact le_of_eq (by ring)

/-- **Expected receipt of a fixed price at a point mass.** At the point mass at `c`, the price `p`
earns `p` if `p ≤ c` and `0` otherwise. -/
theorem integral_anonymousReceipt_dirac (p c : ℝ) :
    ∫ v, anonymousReceipt p (fun _ : Unit => v) ∂Measure.dirac c = if p ≤ c then p else 0 := by
  rw [integral_anonymousReceipt_unit, acceptProb_dirac]
  split_ifs <;> simp

/-- **A fixed price fails on some regular law.** For every price `p` there is a point mass at
some `c > 0`, a regular law on `[0, ∞)`, at which `p` earns less than half the monopoly revenue
`c`. -/
theorem exists_dirac_fixedPrice_lt (p : ℝ) :
    ∃ c > 0, IsRegular (Measure.dirac c) ∧ Measure.dirac c (Iio 0) = 0 ∧
      ∫ v, anonymousReceipt p (fun _ : Unit => v) ∂Measure.dirac c <
        1 / 2 * ∫ v, anonymousReceipt c (fun _ : Unit => v) ∂Measure.dirac c := by
  rcases le_or_gt p 0 with hp | hp
  · refine ⟨1, one_pos, isRegular_dirac 1, by simp, ?_⟩
    rw [integral_anonymousReceipt_dirac, integral_anonymousReceipt_dirac]
    split_ifs <;> linarith
  · have hc : (0 : ℝ) ≤ p / 2 := by positivity
    refine ⟨p / 2, by positivity, isRegular_dirac _, by simp [not_lt.2 hc], ?_⟩
    rw [integral_anonymousReceipt_dirac, integral_anonymousReceipt_dirac]
    split_ifs <;> linarith

/-- **No prior-blind fixed price guarantees half the monopoly revenue.** There is no single
price `p` such that, for every regular probability law on `[0, ∞)`, `p` earns at least half the
supremum of fixed-price revenues. Compare `half_sSup_le_singleSampleRevenue`, where the price
is read from a sample. -/
theorem not_exists_fixedPrice_half :
    ¬ ∃ p : ℝ, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Iio 0) = 0 → IsRegular μ →
      1 / 2 * sSup (range fun q : ℝ => ∫ v, anonymousReceipt q (fun _ : Unit => v) ∂μ) ≤
        ∫ v, anonymousReceipt p (fun _ : Unit => v) ∂μ := by
  rintro ⟨p, hp⟩
  obtain ⟨c, -, hreg, h0, hlt⟩ := exists_dirac_fixedPrice_lt p
  have hbdd : BddAbove (range fun q : ℝ =>
      ∫ v, anonymousReceipt q (fun _ : Unit => v) ∂Measure.dirac c) := by
    refine ⟨quantilePrice (Measure.dirac c) (1 / 2), ?_⟩
    rintro _ ⟨q, rfl⟩
    simp only
    rw [integral_anonymousReceipt_unit]
    exact mul_acceptProb_le h0 hreg q
  have hc := le_csSup hbdd (mem_range_self c)
  have := hp (Measure.dirac c) h0 hreg
  linarith

end FixedPrice

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
