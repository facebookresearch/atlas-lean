/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.QuantileRankPrice
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory Set Filter
open scoped ENNReal Topology
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (quantileLaw rightSlope)

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

namespace RawBKTest

public section

noncomputable def pareto : Measure ℝ := quantileLaw.map (fun q : ℝ => q⁻¹)

instance : IsProbabilityMeasure pareto := by
  constructor
  rw [pareto, Measure.map_apply (measurable_inv : Measurable (fun q : ℝ => q⁻¹))
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem pareto_nonneg : pareto (Set.Iio 0) = 0 := by
  rw [pareto, Measure.map_apply (measurable_inv : Measurable (fun q : ℝ => q⁻¹)) measurableSet_Iio,
    quantileLaw, Measure.restrict_apply ((measurable_inv : Measurable (fun q : ℝ => q⁻¹)) measurableSet_Iio)]
  have he : (fun q : ℝ => q⁻¹) ⁻¹' Set.Iio 0 ∩ Set.Ioc 0 1 = ∅ := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.notMem_empty, iff_false]
    exact fun ⟨h,hq⟩ => not_lt_of_ge (inv_nonneg.mpr hq.1.le) h
  rw [he, measure_empty]

theorem pareto_accept {p : ℝ} (hp : 1 ≤ p) : acceptProb pareto p = p⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [acceptProb, measureReal_def, pareto,
    Measure.map_apply (measurable_inv : Measurable (fun q : ℝ => q⁻¹)) measurableSet_Ici,
    quantileLaw, Measure.restrict_apply ((measurable_inv : Measurable (fun q : ℝ => q⁻¹)) measurableSet_Ici)]
  have he : (fun q : ℝ => q⁻¹) ⁻¹' Set.Ici p ∩ Set.Ioc 0 1 = Set.Ioc 0 p⁻¹ := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_Ioc]
    constructor
    · rintro ⟨h,hq0,hq1⟩
      refine ⟨hq0, ?_⟩
      rw [← one_div]
      apply (le_div_iff₀ hp0).2
      have h' : p ≤ 1 / q := by simpa [one_div] using h
      have hh : p * q ≤ 1 := (le_div_iff₀ hq0).mp h'
      nlinarith [mul_comm p q]
    · rintro ⟨hq0,hq⟩
      refine ⟨?_, hq0, hq.trans (inv_le_one_of_one_le₀ hp)⟩
      rw [← one_div]
      apply (le_div_iff₀ hq0).2
      have h' : q ≤ 1 / p := by simpa [one_div] using hq
      have hh : q * p ≤ 1 := (le_div_iff₀ hp0).mp h'
      nlinarith [mul_comm p q]
  rw [he, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (inv_nonneg.mpr hp0.le)]

private theorem pareto_curve {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) : revenueCurve pareto q = 1 := by
  have he : quantilePrice pareto q = q⁻¹ := by
    apply le_antisymm
    · by_contra! h
      have h1 : 1 ≤ q⁻¹ := (one_le_inv₀ hq.1).mpr hq.2
      have hn := (le_quantilePrice_iff pareto_nonneg hq).mp
        (show quantilePrice pareto q ≤ quantilePrice pareto q from le_rfl)
      rw [pareto_accept (h1.trans h.le)] at hn
      have hh := (inv_lt_inv₀ (lt_trans (inv_pos.mpr hq.1) h) (inv_pos.mpr hq.1)).mpr h
      rw [inv_inv] at hh
      exact (not_lt_of_ge hn) hh
    · apply (le_quantilePrice_iff pareto_nonneg hq).mpr
      rw [pareto_accept ((one_le_inv₀ hq.1).mpr hq.2), inv_inv]
  rw [revenueCurve, he, mul_inv_cancel₀ hq.1.ne']

theorem pareto_regular : IsRegular pareto :=
  (concaveOn_const (1 : ℝ) (convex_Ioc (0 : ℝ) 1)).congr fun _ hq => (pareto_curve hq).symm

-- Actual prices on the product of two unbounded equal-revenue laws, not an abstract curve test.
theorem pareto_two_vickrey :
    (∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => pareto)) = 2 := by
  rw [integral_vickreyPrice_eq_weighted_raw pareto pareto_nonneg 0]
  have hi : (∫ q in (0 : ℝ)..1, revenueCurve pareto q * (1-q)^0) = 1 := by
    calc
      _ = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        rw [uIoc_of_le zero_le_one]
        exact ae_of_all _ fun q hq => by simp [pareto_curve hq]
      _ = 1 := by norm_num
  rw [hi]
  norm_num

private theorem pareto_rightSlope_zero {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    rightSlope (revenueCurve pareto) q = 0 := by
  have hI : ∀ᶠ z in 𝓝 q, z ∈ Set.Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hq
  have he : revenueCurve pareto =ᶠ[𝓝[Set.Ioi q] q] (fun _ => (1 : ℝ)) :=
    (hI.filter_mono nhdsWithin_le_nhds).mono fun z hz => pareto_curve ⟨hz.1,hz.2.le⟩
  have hd := (hasDerivAt_const q (1 : ℝ)).hasDerivWithinAt (s := Set.Ioi q)
  exact (hd.congr_of_eventuallyEq he (pareto_curve ⟨hq.1,hq.2.le⟩)).derivWithin
    (uniqueDiffWithinAt_Ioi q)

private theorem pareto_weightedSlope_zero (n : ℕ) :
    (∫ q in (0 : ℝ)..1, rightSlope (revenueCurve pareto) q * (1-q)^n) = 0 := by
  calc
    _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le zero_le_one]
      have hne : ∀ᵐ q ∂volume, q ≠ (1 : ℝ) := by simp [ae_iff]
      filter_upwards [hne] with q hq hmem
      rw [pareto_rightSlope_zero ⟨hmem.1, lt_of_le_of_ne hmem.2 hq⟩, zero_mul]
    _ = 0 := by simp

-- Dropping the boundary term predicts zero in this example, but the actual price earns two.
example : (∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => pareto)) ≠
    2 * (∫ q in (0 : ℝ)..1, rightSlope (revenueCurve pareto) q * (1-q)^1) := by
  rw [pareto_two_vickrey, pareto_weightedSlope_zero]
  norm_num

theorem pareto_not_integrable : ¬ Integrable (fun x : ℝ => x) pareto := by
  intro h
  have hy : Integrable (fun q : ℝ => q⁻¹) quantileLaw := by
    exact h.comp_measurable (measurable_inv : Measurable (fun q : ℝ => q⁻¹))
  have hi : IntegrableOn (fun q : ℝ => q ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    have h' : IntegrableOn (fun q : ℝ => q⁻¹) (Set.Ioc (0 : ℝ) 1) := hy
    exact (h'.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun q _ => (Real.rpow_neg_one q).symm) measurableSet_Ioo
  have hh := (intervalIntegral.integrableOn_Ioo_rpow_iff
    (show (0 : ℝ) < 1 from zero_lt_one)).mp hi
  exact (lt_irrefl _) hh

example : Integrable (fun t : Fin 2 → ℝ => vickreyPrice t) (Measure.pi fun _ => pareto) :=
  integrable_vickreyPrice_of_rawRegular pareto pareto_nonneg pareto_regular 0


/--
info: 'MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.integral_vickreyPrice_eq_rawSlope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_vickreyPrice_eq_rawSlope

/--
info: 'MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.integral_vickreyPrice_eq_weighted_raw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_vickreyPrice_eq_weighted_raw

/--
info: 'MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.integrable_vickreyPrice_of_rawRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_vickreyPrice_of_rawRegular

end

end RawBKTest

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
