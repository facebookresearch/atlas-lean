/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Client for the arbitrary-regular-law corollary: two bidders with point-mass values `1` and
`2`, outside every density class (atoms, no density).

Regularity of a point mass is proved from the law (linear revenue curve). The mechanism offers
price `1` to each bidder separately with allocation probability `1/2` on acceptance; it is BIC
for all types and reports in `[0, ∞)` and IR at `0`, and its revenue is exactly `1`. The
anonymous-pricing benchmark is computed independently to be `2`: price `2` sells to the second
bidder by acceptance at equality, any higher price sells to nobody. The corollary gives
`1 ≤ 4 · 2`. Payment slices are integrable at every report `s ≥ 0`, including reports off the
support `{1, 2}`, so the faithful corollary applies too.

The next block separates raw regularity from discrete interpolation: two equally likely values
`1` and `2` have a concave interpolated knot curve `min (2 q) 1` but are not `IsRegular`.

The last block holds controls for the hypotheses on the measures:

* a bidder whose value is `-1` almost surely has a regular law, and a mechanism that charges `1`
  at every negative report satisfies every other hypothesis (incentive compatibility on nonnegative
  reports, participation at `0`, integrable slices) with revenue `1`, while every nonnegative
  common price earns `0`: the support hypothesis `ν i (Iio 0) = 0` cannot be dropped;
* for the same law the receipt `0` of the price `0` exceeds `2 R (1/2) = -1`, so the estimate
  used inside the proof of `bddAbove_expectedAnonymousRevenue_of_isRegular` also needs the
  support hypothesis;
* under a measure of mass `2` a constant unit payment has integrable slices but interim payment
  `2`: slice integrability alone does not make `interimPayment` an expected payment. -/

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral

theorem acceptProb_dirac (a p : ℝ) :
    acceptProb (Measure.dirac a) p = if p ≤ a then 1 else 0 := by
  unfold acceptProb
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : p ≤ a <;> simp [h, Set.indicator]

theorem quantilePrice_dirac (a : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice (Measure.dirac a) q = a := by
  have hset : {v | q ≤ acceptProb (Measure.dirac a) v} = Iic a := by
    ext v
    change q ≤ acceptProb (Measure.dirac a) v ↔ v ≤ a
    rw [acceptProb_dirac]
    by_cases h : v ≤ a
    · simp [h, hq1]
    · simp only [h, iff_false, ite_false, not_le]
      exact hq0
  rw [quantilePrice, hset, csSup_Iic]

theorem isRegular_dirac (a : ℝ) : IsRegular (Measure.dirac a) := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
  have hz : s * x + t * y ∈ Ioc (0 : ℝ) 1 := by
    simpa only [smul_eq_mul] using convex_Ioc (0 : ℝ) 1 hx hy hs ht hst
  simp only [revenueCurve, smul_eq_mul, quantilePrice_dirac a hx.1 hx.2,
    quantilePrice_dirac a hy.1 hy.2, quantilePrice_dirac a hz.1 hz.2]
  exact le_of_eq (by ring)

noncomputable def vals : Fin 2 → ℝ := ![1, 2]
noncomputable abbrev ν : Fin 2 → Measure ℝ := fun i => Measure.dirac (vals i)
noncomputable abbrev μ : Measure (Fin 2 → ℝ) := Measure.pi ν

theorem h0 : ∀ i, ν i (Iio 0) = 0 := fun i => by
  rw [Measure.dirac_apply' _ measurableSet_Iio]
  have : 0 ≤ vals i := by fin_cases i <;> norm_num [vals]
  simp [Set.indicator, not_lt.2 this]

/-- Allocation `1/2` to each bidder whose value is at least `1`; payment `1` per unit. -/
noncomputable def alloc (t : Fin 2 → ℝ) (i : Fin 2) : ℝ := if 1 ≤ t i then 1 / 2 else 0
noncomputable def pay (t : Fin 2 → ℝ) (i : Fin 2) : ℝ := alloc t i

theorem hpm : ∀ i, Measurable fun t => alloc t i := fun i =>
  Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) measurable_const
    measurable_const

theorem hp : ∀ t i, alloc t i ∈ Icc (0 : ℝ) 1 := fun t i => by
  unfold alloc
  split_ifs <;> constructor <;> norm_num

theorem hfeas : ∀ t, ∑ i, alloc t i ≤ 1 := fun t => by
  rw [Fin.sum_univ_two]
  unfold alloc
  split_ifs <;> norm_num

theorem hx : ∀ i, Integrable (fun t => pay t i) μ := fun i =>
  Integrable.of_bound ((hpm i).aestronglyMeasurable) (1 / 2)
    (Filter.Eventually.of_forall fun t => by
      unfold pay alloc
      split_ifs <;> norm_num)

theorem interimAlloc_eq (i : Fin 2) (s : ℝ) :
    interimAlloc μ alloc i s = if 1 ≤ s then 1 / 2 else 0 := by
  simp [interimAlloc, alloc, Function.update_self]

theorem interimPayment_eq (i : Fin 2) (s : ℝ) :
    interimPayment μ pay i s = if 1 ≤ s then 1 / 2 else 0 := by
  simp [interimPayment, pay, alloc, Function.update_self]

/-- BIC for every type and report in `[0, b]`, for every `b`. -/
theorem hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc μ alloc i) (interimPayment μ pay i)
    0 b := fun i _ s _ t _ => by
  simp only [truthfulUtility, interimAlloc_eq, interimPayment_eq]
  split_ifs <;> nlinarith

theorem hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc μ alloc i) (interimPayment μ pay i) 0 :=
  fun _ => by
    simp only [truthfulUtility, interimAlloc_eq, interimPayment_eq]
    norm_num

theorem revenue_le_four_mul_AP :
    ∫ t, ∑ i, pay t i ∂μ ≤ 4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law ν h0
    (fun _ => isRegular_dirac _) hpm hp hfeas hx hIC hIR

/-- The mechanism's revenue is exactly `1`. -/
theorem revenue_eq : ∫ t, ∑ i, pay t i ∂μ = 1 := by
  rw [integral_finsetSum _ (fun i _ => hx i)]
  have hi : ∀ i : Fin 2, ∫ t, pay t i ∂μ = 1 / 2 := fun i => by
    have hm : Measurable fun y : ℝ => if 1 ≤ y then (1 / 2 : ℝ) else 0 :=
      Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        measurable_const
    change ∫ t, (fun y : ℝ => if 1 ≤ y then (1 / 2 : ℝ) else 0) (t i) ∂μ = 1 / 2
    rw [integral_comp_eval (μ := ν) hm.aestronglyMeasurable, integral_dirac]
    fin_cases i <;> norm_num [vals]
  simp [hi]

theorem real_Iio_dirac (a r : ℝ) : (Measure.dirac a).real (Iio r) = if a < r then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  by_cases h : a < r <;> simp [h, Set.indicator]

theorem AP_eq (r : ℝ) : ∫ v, anonymousReceipt r v ∂μ = if r ≤ 2 then r else 0 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two, real_Iio_dirac, real_Iio_dirac]
  simp only [vals, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases le_or_gt r 1 with h1 | h1
  · have h2 : r ≤ 2 := by linarith
    simp [not_lt.2 h1, not_lt.2 h2, h2]
  · rcases le_or_gt r 2 with h2 | h2
    · simp [h1, not_lt.2 h2, h2]
    · simp [h1, h2, not_le.2 h2]

/-- Independent computation: the anonymous-pricing benchmark is `2`. -/
theorem AP_sup : sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) = 2 := by
  have hset : (fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0 = Icc 0 2 ∪ {0} := by
    ext y
    simp only [mem_image, mem_Ici, AP_eq, mem_union, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      split_ifs with h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr rfl
    · rintro (⟨h0, h2⟩ | rfl)
      · exact ⟨y, h0, by simp [h2]⟩
      · exact ⟨3, by norm_num, by norm_num⟩
  rw [hset, union_singleton, insert_eq_of_mem (by norm_num : (0 : ℝ) ∈ Icc 0 2),
    csSup_Icc (by norm_num)]

/-- Report slices of the payments are integrable at every report `s ≥ 0`. -/
theorem hslice : HasIntegrableReportSlices μ pay (fun _ => Ici 0) :=
  hasIntegrableReportSlices_of_bounded (y := pay) (fun i => by unfold pay; exact hpm i)
    (C := 1 / 2)
    (fun t i => by
      unfold pay alloc
      split_ifs <;> norm_num [abs_of_nonneg])
    _

/-- The faithful corollary on the same mechanism. -/
theorem revenue_le_four_mul_AP_of_slices :
    ∫ t, ∑ i, pay t i ∂μ ≤ 4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_of_slices ν h0
    (fun _ => isRegular_dirac _) hpm hp hfeas hx hslice hIC hIR

example : (1 : ℝ) ≤ 4 * 2 := by
  have h := revenue_le_four_mul_AP_of_slices
  rw [revenue_eq, AP_sup] at h
  exact h

/-! ### Raw regularity versus discrete interpolation -/

/-- Two equally likely values `1` and `2`. -/
noncomputable def halfHalf : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 1 + ENNReal.ofReal (1 / 2) • Measure.dirac 2

instance : IsProbabilityMeasure halfHalf := ⟨by
  rw [halfHalf, add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

theorem acceptProb_halfHalf (p : ℝ) :
    acceptProb halfHalf p = (if p ≤ 1 then 1 / 2 else 0) + (if p ≤ 2 then 1 / 2 else 0) := by
  rw [acceptProb, measureReal_def, halfHalf, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Ici, Measure.dirac_apply' _ measurableSet_Ici,
    smul_eq_mul, smul_eq_mul]
  by_cases h1 : p ≤ 1 <;> by_cases h2 : p ≤ 2
  · simp only [Set.indicator, mem_Ici, h1, h2, ite_true, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  · exact absurd (h1.trans (by norm_num)) h2
  · simp only [Set.indicator, mem_Ici, h1, h2, ite_true, ite_false, Pi.one_apply, mul_one,
      mul_zero, zero_add]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  · simp [Set.indicator, h1, h2]

theorem quantilePrice_halfHalf {q b : ℝ} (hb : b = 1 ∨ b = 2)
    (hset : {v | q ≤ acceptProb halfHalf v} = Iic b) : quantilePrice halfHalf q = b := by
  rcases hb with rfl | rfl <;> rw [quantilePrice, hset, csSup_Iic]

theorem setOf_half : {v | (1 / 2 : ℝ) ≤ acceptProb halfHalf v} = Iic 2 := by
  ext v
  change (1 / 2 : ℝ) ≤ acceptProb halfHalf v ↔ v ≤ 2
  rw [acceptProb_halfHalf]
  split_ifs with h1 h2 h2 <;> constructor <;> intro h <;> linarith

theorem setOf_threeQuarters : {v | (3 / 4 : ℝ) ≤ acceptProb halfHalf v} = Iic 1 := by
  ext v
  change (3 / 4 : ℝ) ≤ acceptProb halfHalf v ↔ v ≤ 1
  rw [acceptProb_halfHalf]
  split_ifs with h1 h2 h2 <;> constructor <;> intro h <;> linarith

theorem setOf_one : {v | (1 : ℝ) ≤ acceptProb halfHalf v} = Iic 1 := by
  ext v
  change (1 : ℝ) ≤ acceptProb halfHalf v ↔ v ≤ 1
  rw [acceptProb_halfHalf]
  split_ifs with h1 h2 h2 <;> constructor <;> intro h <;> linarith

/-- The raw curve at the knots `1/2`, `1` and between them at `3/4`. -/
theorem revenueCurve_halfHalf :
    revenueCurve halfHalf (1 / 2) = 1 ∧ revenueCurve halfHalf 1 = 1 ∧
      revenueCurve halfHalf (3 / 4) = 3 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [revenueCurve, quantilePrice_halfHalf (Or.inr rfl) setOf_half]
    norm_num
  · rw [revenueCurve, quantilePrice_halfHalf (Or.inl rfl) setOf_one]
    norm_num
  · rw [revenueCurve, quantilePrice_halfHalf (Or.inl rfl) setOf_threeQuarters]
    norm_num

/-- Not raw-regular: `R (3/4) = 3/4` lies below the chord value `1` between the knots. -/
theorem not_isRegular_halfHalf : ¬ IsRegular halfHalf := by
  intro h
  have hc := h.2 (show (1 / 2 : ℝ) ∈ Ioc 0 1 by norm_num) (show (1 : ℝ) ∈ Ioc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hpt : (1 / 2 : ℝ) • (1 / 2 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 3 / 4 := by norm_num
  rw [hpt] at hc
  obtain ⟨h1, h2, h3⟩ := revenueCurve_halfHalf
  simp only [smul_eq_mul, h1, h2, h3] at hc
  norm_num at hc

/-- The knot interpolation `min (2 q) 1` agrees with the raw curve at the knots and is concave
on `[0, 1]`: the law is regular in the interpolated sense. -/
theorem interpolation_halfHalf :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun q => min (2 * q) 1) ∧
      min (2 * (1 / 2 : ℝ)) 1 = revenueCurve halfHalf (1 / 2) ∧
      min (2 * (1 : ℝ)) 1 = revenueCurve halfHalf 1 := by
  obtain ⟨h1, h2, -⟩ := revenueCurve_halfHalf
  refine ⟨⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩, by rw [h1]; norm_num,
    by rw [h2]; norm_num⟩
  simp only [smul_eq_mul]
  have hx1 := min_le_left (2 * x) 1
  have hx2 := min_le_right (2 * x) 1
  have hy1 := min_le_left (2 * y) 1
  have hy2 := min_le_right (2 * y) 1
  refine le_min ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]

/-! ### Controls: negative support and a measure that is not normalized -/

/-- One bidder whose value is `-1` almost surely. -/
noncomputable abbrev νneg : Fin 1 → Measure ℝ := fun _ => Measure.dirac (-1)
noncomputable abbrev μneg : Measure (Fin 1 → ℝ) := Measure.pi νneg

/-- Allocate nothing; charge `1` at every negative report and nothing elsewhere. -/
noncomputable def allocNeg (_t : Fin 1 → ℝ) (_i : Fin 1) : ℝ := 0
noncomputable def payNeg (t : Fin 1 → ℝ) (i : Fin 1) : ℝ := if t i < 0 then 1 else 0

theorem interimPayment_payNeg (i : Fin 1) (s : ℝ) :
    interimPayment μneg payNeg i s = if s < 0 then 1 else 0 := by
  simp [interimPayment, payNeg, Function.update_self]

theorem interimAlloc_allocNeg (i : Fin 1) (s : ℝ) : interimAlloc μneg allocNeg i s = 0 := by
  simp [interimAlloc, allocNeg]

/-- **The support hypothesis cannot be dropped.** Every hypothesis of the factor-four theorems
other than `ν i (Iio 0) = 0` holds, with `A = 0` bounding every nonnegative common price, yet the
revenue is `1`. -/
theorem negative_support_countermodel :
    ¬ (∀ i, νneg i (Iio 0) = 0) ∧ (∀ i, IsRegular (νneg i)) ∧
      (∀ i, Measurable fun t => allocNeg t i) ∧ (∀ t i, allocNeg t i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∑ i, allocNeg t i ≤ 1) ∧ (∀ i, Integrable (fun t => payNeg t i) μneg) ∧
      HasIntegrableReportSlices μneg payNeg (fun _ => Ici 0) ∧
      (∀ i b, IsIncentiveCompatibleOn (interimAlloc μneg allocNeg i)
        (interimPayment μneg payNeg i) 0 b) ∧
      (∀ i, 0 ≤ truthfulUtility (interimAlloc μneg allocNeg i) (interimPayment μneg payNeg i) 0) ∧
      (∀ r, 0 ≤ r → ∫ v, anonymousReceipt r v ∂μneg ≤ 0) ∧
      ∫ t, ∑ i, payNeg t i ∂μneg = 1 := by
  have hmeas : ∀ i, Measurable fun t => payNeg t i := fun i =>
    Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  refine ⟨fun h => ?_, fun _ => isRegular_dirac _, fun _ => measurable_const,
    fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ => by simp [allocNeg], fun i => ?_, fun _ _ _ => ?_,
    fun _ _ s hs t ht => ?_, fun _ => ?_, fun r hr => ?_, ?_⟩
  · have h1 := h 0
    rw [Measure.dirac_apply' _ measurableSet_Iio] at h1
    norm_num [Set.indicator] at h1
  · refine Integrable.of_bound (hmeas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => ?_)
    unfold payNeg
    split_ifs <;> norm_num
  · simp only [payNeg, Function.update_self]
    exact integrable_const _
  · have hs1 : ¬ s < 0 := not_lt.2 hs.1
    have ht1 : ¬ t < 0 := not_lt.2 ht.1
    simp only [truthfulUtility, interimAlloc_allocNeg, interimPayment_payNeg, ite_eq_right hs1,
      ite_eq_right ht1]
    norm_num
  · simp only [truthfulUtility, interimAlloc_allocNeg, interimPayment_payNeg]
    norm_num
  · rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one, real_Iio_dirac,
      ite_eq_left (by linarith : (-1 : ℝ) < r)]
    norm_num
  · simp only [Fin.sum_univ_one]
    have hm : Measurable fun y : ℝ => if y < 0 then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const
    change ∫ t, (fun y : ℝ => if y < 0 then (1 : ℝ) else 0) (t 0) ∂μneg = 1
    rw [integral_comp_eval (μ := νneg) hm.aestronglyMeasurable, integral_dirac]
    norm_num

/-- With the countermodel's data the factor-four conclusion fails. -/
example : ¬ (∫ t, ∑ i, payNeg t i ∂μneg ≤ 4 * 0) := by
  rw [negative_support_countermodel.2.2.2.2.2.2.2.2.2.2]
  norm_num

/-- For the same law, the receipt `0` of the price `0` exceeds `2 R (1/2) = -1`. -/
example : ¬ (∫ v, anonymousReceipt 0 v ∂μneg ≤ ∑ i, 2 * revenueCurve (νneg i) (1 / 2)) := by
  rw [expectedAnonymousRevenue_eq, zero_mul, Fin.sum_univ_one, revenueCurve,
    quantilePrice_dirac (-1) (by norm_num) (by norm_num)]
  norm_num

/-- A measure of mass `2`. -/
noncomputable abbrev μtwo : Measure (Fin 1 → ℝ) := Measure.dirac 0 + Measure.dirac 0

/-- A constant unit payment. -/
noncomputable def payOne (_t : Fin 1 → ℝ) (_i : Fin 1) : ℝ := 1

/-- **Integrable slices under a measure of mass `2`.** Every slice of the constant unit payment is
integrable, but its interim payment is `2`, not an expected payment. -/
example : HasIntegrableReportSlices μtwo payOne (fun _ => Ici 0) ∧
    ∀ s, interimPayment μtwo payOne 0 s = 2 := by
  have hmass : μtwo.real univ = 2 := by
    rw [measureReal_def, add_apply, measure_univ, one_add_one_eq_two,
      ENNReal.toReal_ofNat]
  refine ⟨fun _ _ _ => integrable_const _, fun _ => ?_⟩
  simp only [interimPayment, payOne]
  rw [integral_const, smul_eq_mul, mul_one, hmass]

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_of_slices

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.revenue_le_four_mul_AP_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenue_le_four_mul_AP_of_slices

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.not_isRegular_halfHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_isRegular_halfHalf

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.interpolation_halfHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpolation_halfHalf

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.bddAbove_expectedAnonymousRevenue_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bddAbove_expectedAnonymousRevenue_of_isRegular

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.revenue_le_four_mul_AP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenue_le_four_mul_AP

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.AP_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AP_sup

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral.negative_support_countermodel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms negative_support_countermodel

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
