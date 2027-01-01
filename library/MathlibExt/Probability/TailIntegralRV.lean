/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RegularVariation
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.RegularVariationKaramata
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Corrected regularly-varying tail integral

For a probability measure `μ` on `ℝ` whose combined tail is regularly varying
of index `-α` with `0 < α < 1` and which has tail balance `p`, the first-moment
tail integral satisfies

  `(∫ y in Ioc 0 (c * x), y ∂μ) / (x * combinedTail μ x) → p * α * c ^ (1 - α) / (1 - α)`.

## Source and statement correction

Source: `v1/Atlas/TheoryOfProbability/code/RegularVariation.lean`,
`regularlyVarying_tail_integral`, left unproved in v1. v1 states it for
`0 < α < 2`, `α ≠ 1`, which is false for `α > 1`: for the Pareto tail
`P(|X| > x) = x ^ (-α)` with `α > 1`, the numerator tends to the finite
positive mean `E[X ^+]` while the denominator `x * combinedTail μ x`
tends to `0`, so the ratio diverges to `+∞` (formalized in the test file),
whereas v1's constant `p * α * c ^ (1 - α) / (1 - α)` is negative when
`α > 1`. For `α = 1` the ratio diverges logarithmically. This batch ports
the corrected statement for `0 < α < 1`.

The module uses the canonical `RegularVariation` predicates, strict left/right
and combined tails, and guarded tail balance. The strict left tail is
`μ(Iio(-x))`, so at nonnegative thresholds the combined tail is the real strict
absolute-tail mass. The earlier inclusive `Iic(-x)` representation counted
boundary atoms and is corrected here.

The proof uses eventual positivity in Potter's bound and Karamata's integral
theorem for antitone tails, the pinned Mathlib layer-cake API for the restricted
first moment, and tail balance. No global first moment or no-atoms assumption is
needed.

## Analytic proof references

The mathematical inputs are Potter's bounds and Karamata's integral theorem:
N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge
University Press, 1987, Theorems 1.5.6 and 1.5.11 (direct half), respectively.
Here the integral theorem is used with weight exponent `β = 0` and
`ρ = -α > -1`.

The adapted dyadic Lean development is inspectable in
`MathlibExt/Probability/RegularVariationKaramata.lean` at commit
`e3e3f8ecc896e5925ae9c2b5da576063df868e2e`: `potter_upper` (including its dyadic
lower-bound step) and `karamata_integral`. This module specializes the integral
argument to `β = 0`.
The pre-repair first-moment implementation is
`MathlibExt/Probability/TailIntegralRV.lean` at commit
`88d996e13e6af4f66f6ead91f7b47faf0835c402`. The current proof retains that
analytic argument while using the canonical variation and tail interfaces;
v1 itself supplies the statement, not a proof.

The old globally-positive slow-factor predicate differs from canonical eventual
positivity for a fixed factor. The existential regular-variation predicates can
still be equivalent by patching early factor values. This API/representation
repair does not claim strict generality of the main theorem from that factor
example; tail endpoint and zero-denominator corrections are recorded separately.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace MathlibExt.Probability.TailIntegralRV

open MathlibExt.Probability.RegularVariation

/-- Antitone bounded functions are interval-integrable. -/
theorem intervalIntegrable_of_antitone_bdd {W : ℝ → ℝ} (hW : Antitone W)
    (hWnn : ∀ t, 0 ≤ W t) (hWbdd : ∃ B, ∀ t, W t ≤ B) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable W volume a b := by
  obtain ⟨B, hB⟩ := hWbdd
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne)
    ((hW.measurable).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (hWnn t)]
  exact hB t

/-- Layer-cake formula for the first moment on `(0, a]`: the integral of `y`
over `(0, a]` equals the integral of the right tail minus the endpoint
correction. -/
theorem layerCake_firstMoment {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 ≤ a) :
    ∫ y in Set.Ioc 0 a, y ∂μ
      = ∫ t in (0:ℝ)..a, (rightTail μ t - rightTail μ a) := by
  have hInt : Integrable (fun y : ℝ => y) (μ.restrict (Set.Ioc 0 a)) := by
    apply Measure.integrableOn_of_bounded (M := a) (measure_Ioc_lt_top.ne)
      continuous_id.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : (0:ℝ) ≤ y := (Set.mem_Ioc.mp hy).1.le
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hy0] using (Set.mem_Ioc.mp hy).2
  have hNonneg : (0 : ℝ → ℝ) ≤ᵐ[μ.restrict (Set.Ioc 0 a)] (fun y : ℝ => y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (Set.mem_Ioc.mp hy).1.le
  have hmeas : ∫ y, y ∂(μ.restrict (Set.Ioc 0 a))
      = ∫ t in Set.Ioi (0:ℝ), (μ.restrict (Set.Ioc 0 a)).real {y : ℝ | t < y} :=
    Integrable.integral_eq_integral_meas_lt hInt hNonneg
  rw [hmeas]
  have htrunc : ∫ t in Set.Ioi (0:ℝ), (μ.restrict (Set.Ioc 0 a)).real {y : ℝ | t < y} ∂volume
      = ∫ t in Set.Ioc 0 a, (μ.restrict (Set.Ioc 0 a)).real {y : ℝ | t < y} ∂volume := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
      (Set.Ioc_subset_Ioi_self)
    apply Filter.Eventually.of_forall
    intro t ht
    have ht0 : (0:ℝ) < t := ht.1
    have hta : a < t := by
      have hnot : t ∉ Set.Ioc 0 a := ht.2
      exact lt_of_not_ge (fun h => hnot ⟨ht0, h⟩)
    show ((μ.restrict (Set.Ioc 0 a)) {y : ℝ | t < y}).toReal = 0
    have hempty : {y : ℝ | t < y} ∩ Set.Ioc 0 a = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, -, h2⟩
      linarith [hta]
    have hmeas0 : MeasurableSet {y : ℝ | t < y} :=
      measurableSet_lt measurable_const measurable_id
    rw [Measure.restrict_apply hmeas0, hempty]
    simp
  rw [htrunc, intervalIntegral.integral_of_le ha]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht0 : (0:ℝ) < t := (Set.mem_Ioc.mp ht).1
  have hta : t ≤ a := (Set.mem_Ioc.mp ht).2
  have hset : {y : ℝ | t < y} ∩ Set.Ioc 0 a = Set.Ioc t a := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith [ht0], h2⟩
  have hmeas2 : MeasurableSet {y : ℝ | t < y} :=
    measurableSet_lt measurable_const measurable_id
  show ((μ.restrict (Set.Ioc 0 a)) {y : ℝ | t < y}).toReal
      = (μ (Set.Ioi t)).toReal - (μ (Set.Ioi a)).toReal
  rw [Measure.restrict_apply hmeas2, hset]
  have hunion : μ (Set.Ioi t) = μ (Set.Ioc t a) + μ (Set.Ioi a) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hta]
    exact measure_union
      (Set.disjoint_left.mpr (fun y hy1 hy2 =>
        (not_le.mpr (Set.mem_Ioi.mp hy2)) (Set.mem_Ioc.mp hy1).2)) measurableSet_Ioi
  have hsub : μ (Set.Ioc t a) = μ (Set.Ioi t) - μ (Set.Ioi a) := by
    rw [hunion, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
  rw [hsub]
  exact ENNReal.toReal_sub_of_le (measure_mono (Set.Ioi_subset_Ioi hta)) (measure_ne_top _ _)

/-- **Corrected regularly-varying tail integral.** For a probability measure `μ`
on `ℝ` with regularly varying combined tail of index `-α`, `0 < α < 1`, and
tail balance `p`, the first-moment tail integral satisfies
`(∫ y in Ioc 0 (c * x), y ∂μ) / (x * combinedTail μ x) → p * α * c ^ (1 - α) / (1 - α)`. -/
theorem tailIntegral_tendsto {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) {p : ℝ} (hTB : HasTailBalance μ p)
    (hRV : IsRegularlyVarying (combinedTail μ) (-α)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x => (∫ y in Set.Ioc 0 (c * x), y ∂μ) / (x * combinedTail μ x))
      atTop (𝓝 (p * α * c ^ (1 - α) / (1 - α))) := by
  obtain ⟨hp0, hp1, hTBpos, hbal⟩ := hTB
  have hCanti : Antitone (combinedTail μ) := combinedTail_antitone μ
  have hRanti : Antitone (rightTail μ) := rightTail_antitone μ
  have hCnn : ∀ t, 0 ≤ combinedTail μ t := fun t => combinedTail_nonneg μ t
  have hRnn : ∀ t, 0 ≤ rightTail μ t := fun t => rightTail_nonneg μ t
  have hCbdd : ∃ B, ∀ t, combinedTail μ t ≤ B := ⟨2, fun t => combinedTail_le_two μ t⟩
  have hRbdd : ∃ B, ∀ t, rightTail μ t ≤ B := ⟨1, fun t => rightTail_le_one μ t⟩
  have hCpos : ∀ᶠ x in atTop, 0 < combinedTail μ x := hRV.eventually_pos
  have hCratio : ∀ d : ℝ, 0 < d →
      Tendsto (fun x => combinedTail μ (d * x) / combinedTail μ x)
        atTop (𝓝 (d ^ (-α))) := fun d hd => hRV.ratio_tendsto hd
  have hCInt : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (combinedTail μ) volume a b :=
    fun a b hab => intervalIntegrable_of_antitone_bdd hCanti hCnn hCbdd hab
  have hRInt : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (rightTail μ) volume a b :=
    fun a b hab => intervalIntegrable_of_antitone_bdd hRanti hRnn hRbdd hab
  -- Karamata for the combined tail.
  have hK_C : Tendsto
      (fun x => (∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x))
      atTop (𝓝 (1 / (1 - α))) := by
    simpa only [zero_add, Real.rpow_zero, one_mul, Real.rpow_one, sub_eq_add_neg] using
      karamata_integral (β := 0) hCanti hCnn hCbdd hCpos hCratio (neg_lt_zero.mpr hα)
        le_rfl (by linarith)
  -- Taking u = 1/x in Potter's bound compares the tail at x to its fixed value at 1.
  have hXCbdd : Tendsto (fun x => x * combinedTail μ x) atTop atTop := by
    let δ := (1 - α) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hα1)
    obtain ⟨C, Y, hC, -, hPotter⟩ :=
      potter_upper hCanti hCnn hCbdd hCpos hCratio (neg_lt_zero.mpr hα) hδ
    have h1 : 0 < combinedTail μ 1 := by
      obtain ⟨x, hx, hx1⟩ := (hCpos.and (eventually_ge_atTop (1 : ℝ))).exists
      exact hx.trans_le (hCanti hx1)
    have hle : ∀ᶠ x in atTop, combinedTail μ 1 / C * x ^ δ ≤ x * combinedTail μ x := by
      filter_upwards [eventually_ge_atTop Y, eventually_ge_atTop (1 : ℝ), hCpos] with x hxY hx hxC
      have hx0 := one_pos.trans_le hx
      have h := hPotter x hxY x⁻¹ ⟨inv_pos.mpr hx0, inv_le_one_of_one_le₀ hx⟩
      rw [mul_inv_cancel₀ hx0.ne', Real.inv_rpow hx0.le, ← div_eq_mul_inv,
        div_le_div_iff₀ hxC (Real.rpow_pos_of_pos hx0 _), mul_comm C] at h
      rw [show δ = -α - δ + 1 by dsimp [δ]; ring, Real.rpow_add_one hx0.ne',
        ← mul_assoc, div_mul_eq_mul_div, mul_comm x]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hC).mpr h) hx0.le
    exact tendsto_atTop_mono' atTop hle ((tendsto_rpow_atTop hδ).const_mul_atTop (div_pos h1 hC))
  -- `c * c ^ (-α) = c ^ (1 - α)`, used for the scaled factors below.
  have hc_pow : c * c ^ (-α) = c ^ (1 - α) := by
    have h := Real.rpow_add hc (1:ℝ) (-α)
    rw [Real.rpow_one] at h
    rw [← h, show (1:ℝ) + -α = 1 - α by ring]
  -- Key sandwich: the integrated right tail has the same asymptotics as the
  -- integrated combined tail, scaled by the balance `p`.
  have key : Tendsto (fun x => (∫ t in (0:ℝ)..x, rightTail μ t) / (x * combinedTail μ x))
      atTop (𝓝 (p / (1 - α))) := by
    rw [Metric.tendsto_nhds]
    intro ε' hε'
    set ε := ε' * (1 - α) / 4 with hεdef
    have hεpos : 0 < ε := by
      rw [hεdef]
      exact div_pos (mul_pos hε' (by linarith)) (by norm_num)
    set δ₂ := ε' / (4 * (1 + ε)) with hδ₂def
    have hδ₂pos : 0 < δ₂ := by
      rw [hδ₂def]
      exact div_pos hε' (by positivity)
    have hδ₂le : δ₂ ≤ ε' / 4 := by
      rw [hδ₂def]
      exact div_le_div_of_nonneg_left hε'.le (by norm_num) (by linarith [hεpos])
    have hαne : (1:ℝ) - α ≠ 0 := by linarith
    have h1εne : (1:ℝ) + ε ≠ 0 := by linarith [hεpos]
    have hεL : ε * (1 / (1 - α)) = ε' / 4 := by
      rw [hεdef]
      field_simp
    have h1εδ₂ : (1 + ε) * δ₂ = ε' / 4 := by
      rw [hδ₂def]
      field_simp
    -- the threshold `T` where the balance ratio is within `ε` of `p`
    obtain ⟨T, hT0, hT⟩ :
        ∃ T, 0 ≤ T ∧ ∀ t ≥ T, |rightTail μ t / combinedTail μ t - p| < ε := by
      have h1 : ∀ᶠ t in atTop, |rightTail μ t / combinedTail μ t - p| < ε := by
        filter_upwards [(Metric.tendsto_nhds.mp hbal) ε hεpos] with t ht
        rwa [Real.dist_eq] at ht
      obtain ⟨T, hT⟩ := eventually_atTop.mp h1
      exact ⟨max T 0, le_max_right _ _, fun t ht => hT t (le_trans (le_max_left _ _) ht)⟩
    have hbounds : ∀ t ≥ T, (p - ε) * combinedTail μ t ≤ rightTail μ t ∧
        rightTail μ t ≤ (p + ε) * combinedTail μ t := by
      intro t ht
      have h := hT t ht
      by_cases hC : combinedTail μ t = 0
      · have hR : rightTail μ t = 0 := by
          have hle : rightTail μ t ≤ combinedTail μ t :=
            le_add_of_nonneg_right (leftTail_nonneg μ t)
          rw [hC] at hle
          exact le_antisymm hle (hRnn t)
        rw [hC, hR]
        constructor <;> simp
      · have hCpos' : 0 < combinedTail μ t :=
          lt_of_le_of_ne (hCnn t) (fun h => hC h.symm)
        have h1 : p - ε < rightTail μ t / combinedTail μ t := by
          have := (abs_lt.mp h).1
          linarith
        have h2 : rightTail μ t / combinedTail μ t < p + ε := by
          have := (abs_lt.mp h).2
          linarith
        constructor
        · exact (lt_div_iff₀ hCpos').mp h1 |>.le
        · exact (div_lt_iff₀ hCpos').mp h2 |>.le
    -- integral bounds at `x ≥ T`
    have hKev : ∀ᶠ x in atTop,
        |(∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x) - 1 / (1 - α)| < δ₂ := by
      filter_upwards [(Metric.tendsto_nhds.mp hK_C) δ₂ hδ₂pos] with x hx
      rwa [Real.dist_eq] at hx
    have hXev : ∀ᶠ x in atTop, 8 * T / ε' ≤ x * combinedTail μ x :=
      (tendsto_atTop.mp hXCbdd) (8 * T / ε')
    filter_upwards [eventually_ge_atTop (max T 1), hKev, hXev, hCpos] with x hxT hxK hxXC hxC
    have hxT' : T ≤ x := le_trans (le_max_left _ _) hxT
    have hx1 : (1:ℝ) ≤ x := le_trans (le_max_right _ _) hxT
    have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
    have hxCpos : 0 < x * combinedTail μ x := mul_pos hxpos hxC
    have hxCne : x * combinedTail μ x ≠ 0 := ne_of_gt hxCpos
    -- integral identities and bounds
    have hsplitR : (∫ t in (0:ℝ)..x, rightTail μ t)
        = (∫ t in (0:ℝ)..T, rightTail μ t) + (∫ t in (T:ℝ)..x, rightTail μ t) :=
      (intervalIntegral.integral_add_adjacent_intervals (hRInt 0 T hT0) (hRInt T x hxT')).symm
    have hsplitC : (∫ t in (0:ℝ)..x, combinedTail μ t)
        = (∫ t in (0:ℝ)..T, combinedTail μ t) + (∫ t in (T:ℝ)..x, combinedTail μ t) :=
      (intervalIntegral.integral_add_adjacent_intervals (hCInt 0 T hT0) (hCInt T x hxT')).symm
    have hRT : (∫ t in (0:ℝ)..T, rightTail μ t) ≤ T := by
      calc (∫ t in (0:ℝ)..T, rightTail μ t) ≤ ∫ t in (0:ℝ)..T, (1:ℝ) :=
            intervalIntegral.integral_mono_on hT0 (hRInt 0 T hT0) intervalIntegrable_const
              (fun t _ => rightTail_le_one μ t)
        _ = T := by rw [intervalIntegral.integral_const]; simp
    have hRTnn : 0 ≤ ∫ t in (0:ℝ)..T, rightTail μ t :=
      intervalIntegral.integral_nonneg hT0 (fun t _ => hRnn t)
    have hCT : (∫ t in (0:ℝ)..T, combinedTail μ t) ≤ 2 * T := by
      calc (∫ t in (0:ℝ)..T, combinedTail μ t) ≤ ∫ t in (0:ℝ)..T, (2:ℝ) :=
            intervalIntegral.integral_mono_on hT0 (hCInt 0 T hT0) intervalIntegrable_const
              (fun t _ => combinedTail_le_two μ t)
        _ = 2 * T := by
            rw [intervalIntegral.integral_const]
            simp only [sub_zero, smul_eq_mul]
            ring
    have hCTnn : 0 ≤ ∫ t in (0:ℝ)..T, combinedTail μ t :=
      intervalIntegral.integral_nonneg hT0 (fun t _ => hCnn t)
    have hTRhi : (∫ t in (T:ℝ)..x, rightTail μ t)
        ≤ (p + ε) * (∫ t in (T:ℝ)..x, combinedTail μ t) := by
      have h := intervalIntegral.integral_mono_on hxT' (hRInt T x hxT')
        ((hCInt T x hxT').const_mul (p + ε)) (fun t ht => (hbounds t ht.1).2)
      rwa [intervalIntegral.integral_const_mul] at h
    have hTRlo : (p - ε) * (∫ t in (T:ℝ)..x, combinedTail μ t)
        ≤ ∫ t in (T:ℝ)..x, rightTail μ t := by
      have h := intervalIntegral.integral_mono_on hxT' ((hCInt T x hxT').const_mul (p - ε))
        (hRInt T x hxT') (fun t ht => (hbounds t ht.1).1)
      rwa [intervalIntegral.integral_const_mul] at h
    have hTxxC : (∫ t in (T:ℝ)..x, combinedTail μ t)
        ≤ ∫ t in (0:ℝ)..x, combinedTail μ t := by
      rw [hsplitC]
      exact le_add_of_nonneg_left hCTnn
    have hupper : (∫ t in (0:ℝ)..x, rightTail μ t)
        ≤ T + (p + ε) * (∫ t in (0:ℝ)..x, combinedTail μ t) := by
      rw [hsplitR]
      calc (∫ t in (0:ℝ)..T, rightTail μ t) + (∫ t in (T:ℝ)..x, rightTail μ t)
          ≤ T + (p + ε) * (∫ t in (T:ℝ)..x, combinedTail μ t) := add_le_add hRT hTRhi
        _ ≤ T + (p + ε) * (∫ t in (0:ℝ)..x, combinedTail μ t) :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hTxxC (by linarith [hp0, hεpos]))
    have hpeC : (p - ε) * (∫ t in (0:ℝ)..T, combinedTail μ t) ≤ 2 * T := by
      by_cases hpe : 0 ≤ p - ε
      · calc (p - ε) * (∫ t in (0:ℝ)..T, combinedTail μ t)
            ≤ 1 * (2 * T) := mul_le_mul (by linarith [hp1, hεpos]) hCT hCTnn (by norm_num)
          _ = 2 * T := by ring
      · have hpe' : p - ε < 0 := lt_of_not_ge hpe
        have hnonpos : (p - ε) * (∫ t in (0:ℝ)..T, combinedTail μ t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt hpe') hCTnn
        linarith [hnonpos, hT0]
    have hlower : (p - ε) * (∫ t in (0:ℝ)..x, combinedTail μ t) - 2 * T
        ≤ ∫ t in (0:ℝ)..x, rightTail μ t := by
      rw [hsplitR]
      have h2 : (∫ t in (T:ℝ)..x, combinedTail μ t)
          = (∫ t in (0:ℝ)..x, combinedTail μ t) - (∫ t in (0:ℝ)..T, combinedTail μ t) := by
        rw [hsplitC]; ring
      calc (p - ε) * (∫ t in (0:ℝ)..x, combinedTail μ t) - 2 * T
          = (p - ε) * (∫ t in (0:ℝ)..x, combinedTail μ t)
              - (p - ε) * (∫ t in (0:ℝ)..T, combinedTail μ t)
              + ((p - ε) * (∫ t in (0:ℝ)..T, combinedTail μ t) - 2 * T) := by ring
        _ ≤ (p - ε) * (∫ t in (0:ℝ)..x, combinedTail μ t)
              - (p - ε) * (∫ t in (0:ℝ)..T, combinedTail μ t) := by linarith [hpeC]
        _ = (p - ε) * (∫ t in (T:ℝ)..x, combinedTail μ t) := by rw [h2]; ring
        _ ≤ ∫ t in (T:ℝ)..x, rightTail μ t := hTRlo
        _ ≤ (∫ t in (0:ℝ)..T, rightTail μ t) + (∫ t in (T:ℝ)..x, rightTail μ t) :=
            le_add_of_nonneg_left hRTnn
    -- ratio bounds
    have hTX : T / (x * combinedTail μ x) ≤ ε' / 8 := by
      by_cases hTz : T = 0
      · rw [hTz]
        simp only [zero_div]
        exact (div_pos hε' (by norm_num)).le
      · have hTpos : 0 < T := lt_of_le_of_ne hT0 (fun h => hTz h.symm)
        have h1 : T / (x * combinedTail μ x) ≤ T / (8 * T / ε') :=
          div_le_div_of_nonneg_left hTpos.le (div_pos (mul_pos (by norm_num) hTpos) hε') hxXC
        have h2 : T / (8 * T / ε') = ε' / 8 := by field_simp
        rw [h2] at h1
        exact h1
    have h2TX : 2 * T / (x * combinedTail μ x) ≤ ε' / 4 := by
      rw [mul_div_assoc]
      linarith [hTX]
    have hKi : (∫ t in (0:ℝ)..x, rightTail μ t) / (x * combinedTail μ x)
        ≤ (p + ε) * ((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x))
          + ε' / 8 := by
      rw [div_le_iff₀ hxCpos]
      have hTX' : T ≤ ε' / 8 * (x * combinedTail μ x) := (div_le_iff₀ hxCpos).mp hTX
      calc (∫ t in (0:ℝ)..x, rightTail μ t)
          ≤ T + (p + ε) * (∫ t in (0:ℝ)..x, combinedTail μ t) := hupper
        _ ≤ ε' / 8 * (x * combinedTail μ x)
              + (p + ε) * (∫ t in (0:ℝ)..x, combinedTail μ t) := by linarith [hTX']
        _ = ((p + ε) * ((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x))
              + ε' / 8) * (x * combinedTail μ x) := by
            field_simp
            ring
    have hLo : (p - ε) * ((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x))
        - ε' / 4
        ≤ (∫ t in (0:ℝ)..x, rightTail μ t) / (x * combinedTail μ x) := by
      rw [le_div_iff₀ hxCpos]
      have h2T : 2 * T ≤ ε' / 4 * (x * combinedTail μ x) :=
        (div_le_iff₀ hxCpos).mp h2TX
      have h3 : ((p - ε) * ((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x))
          - ε' / 4) * (x * combinedTail μ x)
          = (p - ε) * (∫ t in (0:ℝ)..x, combinedTail μ t)
            - ε' / 4 * (x * combinedTail μ x) := by
        field_simp
      rw [h3]
      linarith [hlower, h2T]
    -- the product error terms
    have hprod1 : (-(1 + ε)) * δ₂ ≤ (p - ε) *
        (((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x)) - 1 / (1 - α)) := by
      have habs : |(p - ε) *
          (((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x)) - 1 / (1 - α))|
          ≤ (1 + ε) * δ₂ := by
        rw [abs_mul]
        exact mul_le_mul (by { rw [abs_le]; constructor <;> linarith [hp0, hp1, hεpos] })
          (le_of_lt hxK) (abs_nonneg _) (by linarith [hεpos])
      have h := le_trans (neg_le_neg habs) (neg_abs_le _)
      rwa [← neg_mul] at h
    have hprod2 : (p + ε) *
        (((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x)) - 1 / (1 - α))
        ≤ (1 + ε) * δ₂ := by
      calc (p + ε) *
            (((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x)) - 1 / (1 - α))
          ≤ |(p + ε) *
            (((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x)) - 1 / (1 - α))| :=
            le_abs_self _
        _ = (p + ε) *
            |((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x)) - 1 / (1 - α)| := by
            rw [abs_mul, abs_of_nonneg (by linarith [hp0, hεpos])]
        _ ≤ (1 + ε) * δ₂ :=
            mul_le_mul (by linarith [hp1]) (le_of_lt hxK) (abs_nonneg _) (by linarith [hεpos])
    have hA1 : (p - ε) * ((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x))
        ≥ (p - ε) * (1 / (1 - α)) - (1 + ε) * δ₂ := by linarith [hprod1]
    have hA2 : (p + ε) * ((∫ t in (0:ℝ)..x, combinedTail μ t) / (x * combinedTail μ x))
        ≤ (p + ε) * (1 / (1 - α)) + (1 + ε) * δ₂ := by linarith [hprod2]
    rw [Real.dist_eq, abs_lt]
    constructor
    · -- `-ε' < ratio - p / (1 - α)`
      have h1 : (p - ε) * (1 / (1 - α)) = p / (1 - α) - ε * (1 / (1 - α)) := by ring
      linarith [hLo, hA1, h1, hεL, h1εδ₂, hε']
    · -- `ratio - p / (1 - α) < ε'`
      have h2 : (p + ε) * (1 / (1 - α)) = p / (1 - α) + ε * (1 / (1 - α)) := by ring
      linarith [hKi, hA2, h2, hεL, h1εδ₂, hε']
  -- The `c`-scaled factors.
  have hB : Tendsto (fun x => c * (rightTail μ (c * x) / combinedTail μ x))
      atTop (𝓝 (p * c ^ (1 - α))) := by
    have h1 : Tendsto (fun x => rightTail μ (c * x) / combinedTail μ x)
        atTop (𝓝 (p * c ^ (-α))) := by
      have hbal_c : Tendsto (fun x => rightTail μ (c * x) / combinedTail μ (c * x))
          atTop (𝓝 p) :=
        hbal.comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)
      have hC_c : Tendsto (fun x => combinedTail μ (c * x) / combinedTail μ x)
          atTop (𝓝 (c ^ (-α))) :=
        hCratio c hc
      have h := hbal_c.mul hC_c
      refine Filter.Tendsto.congr' ?_ h
      filter_upwards [(Filter.Tendsto.const_mul_atTop hc tendsto_id).eventually hCpos]
        with x hxCcx
      have hCcx : combinedTail μ (c * x) ≠ 0 := ne_of_gt hxCcx
      field_simp
    have hlimB : c * (p * c ^ (-α)) = p * c ^ (1 - α) := by
      calc c * (p * c ^ (-α)) = p * (c * c ^ (-α)) := by ring
        _ = p * c ^ (1 - α) := by rw [hc_pow]
    rw [← hlimB]
    exact h1.const_mul c
  have hCfactor : Tendsto (fun x => c * (combinedTail μ (c * x) / combinedTail μ x))
      atTop (𝓝 (c ^ (1 - α))) := by
    rw [← hc_pow]
    exact (hCratio c hc).const_mul c
  have hA : Tendsto (fun x => (∫ t in (0:ℝ)..(c * x), rightTail μ t) / (x * combinedTail μ x))
      atTop (𝓝 (p * c ^ (1 - α) / (1 - α))) := by
    have hkey_c : Tendsto
        (fun x => (∫ t in (0:ℝ)..(c * x), rightTail μ t) / ((c * x) * combinedTail μ (c * x)))
        atTop (𝓝 (p / (1 - α))) :=
      key.comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)
    have hprod := hkey_c.mul hCfactor
    have hlim : p / (1 - α) * c ^ (1 - α) = p * c ^ (1 - α) / (1 - α) := by
      rw [div_mul_eq_mul_div]
    rw [hlim] at hprod
    refine Filter.Tendsto.congr' ?_ hprod
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (Filter.Tendsto.const_mul_atTop hc tendsto_id).eventually hCpos, hCpos]
      with x hxpos hxCcx hxC
    have hCcx : combinedTail μ (c * x) ≠ 0 := ne_of_gt hxCcx
    have hxne : x ≠ 0 := ne_of_gt hxpos
    have hcne : c ≠ 0 := ne_of_gt hc
    field_simp
  have hmain : Tendsto (fun x => (∫ y in Set.Ioc 0 (c * x), y ∂μ) / (x * combinedTail μ x))
      atTop (𝓝 (p * c ^ (1 - α) / (1 - α) - p * c ^ (1 - α))) := by
    have hEq : (fun x => (∫ y in Set.Ioc 0 (c * x), y ∂μ) / (x * combinedTail μ x))
        =ᶠ[atTop] (fun x => (∫ t in (0:ℝ)..(c * x), rightTail μ t) / (x * combinedTail μ x)
          - c * (rightTail μ (c * x) / combinedTail μ x)) := by
      filter_upwards [eventually_gt_atTop (0:ℝ), hCpos] with x hxpos hxC
      have hcx : 0 ≤ c * x := mul_nonneg hc.le hxpos.le
      have hxne : x ≠ 0 := ne_of_gt hxpos
      have hCxne : combinedTail μ x ≠ 0 := ne_of_gt hxC
      rw [layerCake_firstMoment hcx,
        intervalIntegral.integral_sub (hRInt 0 (c * x) hcx) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp
    exact Filter.Tendsto.congr' hEq.symm (hA.sub hB)
  have hfinal : p * c ^ (1 - α) / (1 - α) - p * c ^ (1 - α)
      = p * α * c ^ (1 - α) / (1 - α) := by
    have hne : (1:ℝ) - α ≠ 0 := by linarith
    field_simp
    ring
  rw [hfinal] at hmain
  exact hmain

#print axioms layerCake_firstMoment
#print axioms tailIntegral_tendsto

end MathlibExt.Probability.TailIntegralRV
