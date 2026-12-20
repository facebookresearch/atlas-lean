/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.PaymentCurve
public import MathlibExt.GameTheory.MechanismDesign.RegularHighPriceLimit

@[expose] public section

/-! # Raw regularity gives an extended regular law

The primitive of the right slope extends the raw curve from `(0,1)` to a continuous function
on `[0,1]`. Its uniform quantile realization has the original law because endpoints have zero
quantile mass. The realization theorem then identifies both endpoint revenues, including the
high-price limit, without assuming continuity at an endpoint or an attained monopoly price.
-/

open MeasureTheory Set Filter Topology
namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
open RevenueCurveLaw (rightSlope quantileLaw valueLaw)

/-- A nonnegative probability law whose raw revenue curve is concave on positive quantiles
is regular in the extended-curve convention, including both endpoint conditions. -/
theorem extended_regular_of_raw {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (hr : SingleItemPricing.IsRegular μ) : IsRegular μ := by
  let g := SingleItemPricing.revenueCurve μ
  have hn (q : ℝ) (hq : q ∈ Ioc (0 : ℝ) 1) : 0 ≤ g q :=
    mul_nonneg hq.1.le (SingleItemPricing.quantilePrice_nonneg h0 hq.1 hq.2)
  let f := fun s : ℝ => SingleItemPricing.limitAtZero g + ∫ q in (0 : ℝ)..s, rightSlope g q
  have hc : ContinuousOn f (Icc 0 1) := continuousOn_const.add
    (SingleItemPricing.continuousOn_primitive_rightSlope hr hn)
  have he : EqOn g f (Ioo (0 : ℝ) 1) := fun _ hq =>
    SingleItemPricing.eq_limitAtZero_add_integral hr hn hq.1 hq.2
  have hh : ConcaveOn ℝ (Icc 0 1) f := SingleItemPricing.concaveOn_Icc_of_concaveOn_Ioo hc
    ((hr.subset Ioo_subset_Ioc_self (convex_Ioo 0 1)).congr he)
  have hnonneg {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ f z := by
    apply ge_of_tendsto (SingleItemPricing.tendsto_comp_towardHalf hc hz)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [← he (SingleItemPricing.towardHalf_mem_Ioo hz ht)]
    exact hn _ (Ioo_subset_Ioc_self (SingleItemPricing.towardHalf_mem_Ioo hz ht))
  have hmap : valueLaw f = μ := by
    unfold valueLaw quantileLaw
    rw [← SingleItemPricing.map_quantilePrice_restrict_Ioc h0]
    apply Measure.map_congr
    change ∀ᵐ q ∂volume.restrict (Ioc (0 : ℝ) 1), f q / q = SingleItemPricing.quantilePrice μ q
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (1 : ℝ))]
      with q hq hI
    rw [← he ⟨hI.1, lt_of_le_of_ne hI.2 hq⟩]
    change q * SingleItemPricing.quantilePrice μ q / q = _
    exact mul_div_cancel_left₀ _ hI.1.ne'
  exact hmap ▸ (isRegular_valueLaw hh hc (hnonneg ⟨le_rfl, zero_le_one⟩)
    (hnonneg ⟨zero_le_one, le_rfl⟩)).1

/-- **Compatibility with the public high-price limit.** For a regular law in the extended
convention, the private endpoint condition `p (1 - leftCDF μ p) → revenueCurve μ 0` is exactly the
public statement `p · μ [p, ∞) → limitAtZero (SingleItemPricing.revenueCurve μ)`. -/
theorem tendsto_extended_iff_public {μ : Measure ℝ} (h : IsRegular μ) :
    Tendsto (fun p => p * (1 - leftCDF μ p)) atTop (𝓝 (revenueCurve μ 0)) ↔
      Tendsto (fun p => p * μ.real (Ici p)) atTop
        (𝓝 (SingleItemPricing.limitAtZero (SingleItemPricing.revenueCurve μ))) := by
  let _ : IsProbabilityMeasure μ := h.1.1
  rw [raw_limit_eq_extended h]
  simp only [real_Ici_eq]

/-- The endpoint condition of `extended_regular_of_raw`, read through the public theorem. -/
theorem tendsto_extended_of_raw {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (hr : SingleItemPricing.IsRegular μ) :
    Tendsto (fun p => p * (1 - leftCDF μ p)) atTop (𝓝 (revenueCurve μ 0)) :=
  (tendsto_extended_iff_public (extended_regular_of_raw h0 hr)).2
    (SingleItemPricing.tendsto_mul_real_Ici_limitAtZero h0 hr)

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
