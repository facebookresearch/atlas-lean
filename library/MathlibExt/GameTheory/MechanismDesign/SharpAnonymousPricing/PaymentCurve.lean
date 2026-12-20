/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Realization
public import MathlibExt.GameTheory.MechanismDesign.VirtualSurplusBound

@[expose] public section

/-! # Relating payments to the extended revenue curves

The raw revenue curve on positive quantiles agrees with the curve used in the anonymous-pricing
bound. At quantile zero the former is zero by definition; it is its *right limit* that agrees
with the latter's endpoint. This matters for buyers with an equal-revenue tail.
-/

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- The unrestricted real-price quantile and the nonnegative-price quantile agree at every
positive quantile of a nonnegative probability law, including quantile one. -/
theorem raw_quantilePrice_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) : SingleItemPricing.quantilePrice μ q = quantilePrice μ q := by
  apply le_antisymm
  · apply (le_quantilePrice_iff h0 hq.1 hq.2
      (SingleItemPricing.quantilePrice_nonneg h0 hq.1 hq.2)).2
    have ht := SingleItemPricing.le_acceptProb_quantilePrice h0 hq.2
    change q ≤ μ.real (Ici (SingleItemPricing.quantilePrice μ q)) at ht
    rw [real_Ici_eq] at ht
    linarith
  · refine le_csSup (SingleItemPricing.bddAbove_setOf_le_acceptProb hq.1) ?_
    change q ≤ μ.real (Ici (quantilePrice μ q))
    rw [real_Ici_eq]
    linarith only [leftCDF_quantilePrice_le h0 hq.2]

/-- For a measure `μ` satisfying `IsRegular μ` (nonnegative probability law with continuous
concave extended revenue curve), `SingleItemPricing.revenueCurve μ` agrees with
`SharpAnonymousPricing.revenueCurve μ` on `(0, 1]`. -/
theorem raw_revenueCurve_eq {μ : Measure ℝ} (h : IsRegular μ) :
    EqOn (SingleItemPricing.revenueCurve μ) (revenueCurve μ) (Ioc (0 : ℝ) 1) := by
  let _ : IsProbabilityMeasure μ := h.1.1
  intro q hq
  rw [SingleItemPricing.revenueCurve, revenueCurve_of_ne hq.1.ne', raw_quantilePrice_eq h.1.2 hq]

/-- If `μ` satisfies `SharpAnonymousPricing.IsRegular μ`, then `μ` satisfies
`SingleItemPricing.IsRegular μ` (concavity of the raw revenue curve on `(0, 1]`). -/
theorem raw_regular_of_extended {μ : Measure ℝ} (h : IsRegular μ) : SingleItemPricing.IsRegular μ :=
  (h.2.2.2.subset Ioc_subset_Icc_self (convex_Ioc _ _)).congr
    (fun _ hq => (raw_revenueCurve_eq h hq).symm)

/-- For a nonnegative regular law, the right limit of the raw curve is the extended curve's
left endpoint. This value need not be zero. -/
theorem raw_limit_eq_extended {μ : Measure ℝ} (h : IsRegular μ) :
    SingleItemPricing.limitAtZero (SingleItemPricing.revenueCurve μ) = revenueCurve μ 0 := by
  let _ : IsProbabilityMeasure μ := h.1.1
  have hraw := SingleItemPricing.tendsto_limitAtZero (raw_regular_of_extended h)
    (fun x hx => mul_nonneg hx.1.le (SingleItemPricing.quantilePrice_nonneg h.1.2 hx.1 hx.2))
  have hm : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
  have he : revenueCurve μ =ᶠ[𝓝[>] 0] SingleItemPricing.revenueCurve μ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact (raw_revenueCurve_eq h ⟨hx.1, hx.2.le⟩).symm
  have ht := ((h.2.2.1 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hm).tendsto
  exact tendsto_nhds_unique hraw (ht.congr' he)

/-- For a measure `μ` satisfying `IsRegular μ`, the raw and extended revenue curves induce the
same virtual-value law: `virtualLaw (SingleItemPricing.revenueCurve μ) = virtualLaw
(SharpAnonymousPricing.revenueCurve μ)`. -/
theorem raw_virtualLaw_eq {μ : Measure ℝ} (h : IsRegular μ) :
    virtualLaw (SingleItemPricing.revenueCurve μ) = virtualLaw (revenueCurve μ) := by
  apply Measure.map_congr
  change ∀ᵐ q ∂volume.restrict (Ioc (0 : ℝ) 1),
    rightSlope (SingleItemPricing.revenueCurve μ) q = rightSlope (revenueCurve μ) q
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards
    [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (1 : ℝ))] with q hn hq
  have hq1 : q < 1 := lt_of_le_of_ne hq.2 hn
  refine Filter.EventuallyEq.derivWithin_eq ?_ (raw_revenueCurve_eq h hq)
  filter_upwards [Ioo_mem_nhdsGT hq1] with x hx
  exact raw_revenueCurve_eq h ⟨hq.1.trans hx.1, hx.2.le⟩

/-- For independent marginals `μ i` each satisfying `IsRegular (μ i)` and any mechanism `M`
satisfying `M.IsBayesOptimalCandidate μ` (ex-post feasibility, integrable real own-report slices
and coordinate payments, all-real-report BIC, and marginal-a.e. interim IR) with jointly
measurable allocations `∀ i, Measurable fun t => M.alloc t i`, `M.revenue μ` is at most `∑ i,
revenueCurve (μ i) 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (revenueCurve (μ i))).real (Ici
x)))`. -/
theorem revenue_le_extended_virtual_surplus {n : ℕ} (μ : Fin n → Measure ℝ)
    (h : ∀ i, IsRegular (μ i)) (M : Mechanism n) (hm : M.IsBayesOptimalCandidate μ)
    (hpm : ∀ i, Measurable fun t => M.alloc t i) :
    M.revenue μ ≤ (∑ i, revenueCurve (μ i) 0) + ∫ x in Ioi (0 : ℝ),
      (1 - ∏ i, (1 - (virtualLaw (revenueCurve (μ i))).real (Ici x))) := by
  let _ (i : Fin n) : IsProbabilityMeasure (μ i) := (h i).1.1
  rcases hm with ⟨⟨hn, hfeas, _, hslice, hpay⟩, hIC, hIR⟩
  have hp (t : Fin n → ℝ) (i : Fin n) : M.alloc t i ∈ Icc (0 : ℝ) 1 :=
    ⟨hn t i, (Finset.single_le_sum (fun j _ => hn t j) (Finset.mem_univ i)).trans (hfeas t)⟩
  have hb := SingleItemPricing.integral_sum_payment_le_virtualCDF_of_slices
    (ν := μ) (p := M.alloc) (x := M.pay) (fun i => (h i).1.2)
    (fun i => raw_regular_of_extended (h i)) hpm hp hfeas hpay (fun i s _ => hslice i s)
    (fun i => (hIC i).mono fun _ ht s _ => ht s) hIR
  rw [SingleItemPricing.integral_one_sub_prod_virtualCDF_strict (ν := μ)] at hb
  have hF (i : Fin n) (x : ℝ) : (virtualLaw (revenueCurve (μ i))).real (Iio x) =
      1 - (virtualLaw (revenueCurve (μ i))).real (Ici x) := by
    rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
  simpa only [Mechanism.revenue, fun i => raw_limit_eq_extended (h i),
    fun i => raw_virtualLaw_eq (h i), hF] using hb

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
