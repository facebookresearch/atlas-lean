/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.VirtualRevenueSupport
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Client for the carrier version.

The value is `3` for sure. The mechanism sells to every report but charges `3` only at the
report `3`, the only type of the carrier `{3}`. It is truthful and individually rational on the
carrier, and not incentive compatible on `[0, ∞)`: type `3` gains `3` by reporting `0`
(`not_isIncentiveCompatibleOn`), so the bound for mechanisms truthful at every type does not
apply. The carrier version gives `3 ≤ 3`, tight. -/

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)

namespace MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueSupport

/-! ### The point mass at `3` -/

noncomputable abbrev δ3 : Measure ℝ := Measure.dirac 3

theorem acceptProb_δ3 (p : ℝ) : acceptProb δ3 p = if p ≤ 3 then 1 else 0 := by
  unfold acceptProb
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : p ≤ 3 <;> simp [h, Set.indicator]

theorem δ3_Iio_zero : δ3 (Iio 0) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iio]
  simp [Set.indicator]

theorem quantilePrice_δ3 {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) : quantilePrice δ3 q = 3 := by
  have hset : {v | q ≤ acceptProb δ3 v} = Iic 3 := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_δ3]
    by_cases h : v ≤ 3
    · simp [h, hq.2]
    · simp only [h, iff_false, ite_false, not_le]
      exact hq.1
  rw [quantilePrice, hset, csSup_Iic]

theorem revenueCurve_δ3 {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) : revenueCurve δ3 q = 3 * q := by
  rw [revenueCurve, quantilePrice_δ3 hq, mul_comm]

theorem isRegular_δ3 : IsRegular δ3 := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Ioc (0 : ℝ) 1 := convex_Ioc 0 1 hx hy ha hb hab
  rw [revenueCurve_δ3 hx, revenueCurve_δ3 hy, revenueCurve_δ3 hz]
  simp only [smul_eq_mul]
  exact le_of_eq (by ring)

theorem rightSlope_δ3 {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    rightSlope (revenueCurve δ3) q = 3 := by
  have hev : revenueCurve δ3 =ᶠ[𝓝[Ioi q] q] fun x => 3 * x := by
    filter_upwards [Ioo_mem_nhdsGT hq.2] with x hx
    exact revenueCurve_δ3 ⟨hq.1.trans hx.1, hx.2.le⟩
  have hd : HasDerivWithinAt (revenueCurve δ3) 3 (Ioi q) q := by
    have h1 : HasDerivWithinAt (fun x : ℝ => 3 * x) 3 (Ioi q) q := by
      simpa using (hasDerivWithinAt_id q (Ioi q)).const_mul (3 : ℝ)
    exact h1.congr_of_eventuallyEq hev (revenueCurve_δ3 ⟨hq.1, hq.2.le⟩)
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi q)

theorem limitAtZero_δ3 : limitAtZero (revenueCurve δ3) = 0 := by
  have hint : ∫ q in (0 : ℝ)..(1 / 2), rightSlope (revenueCurve δ3) q = 3 / 2 := by
    have : ∫ q in (0 : ℝ)..(1 / 2), rightSlope (revenueCurve δ3) q =
        ∫ q in (0 : ℝ)..(1 / 2), (3 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 / 2 : ℝ))]
        with q hq12 hq
      rw [uIoc_of_le (by norm_num)] at hq
      exact rightSlope_δ3 ⟨hq.1, by linarith [lt_of_le_of_ne hq.2 hq12]⟩
    rw [this, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rw [limitAtZero, hint, revenueCurve_δ3 ⟨by norm_num, by norm_num⟩]; norm_num

/-- The virtual-revenue value of an allocation that is `1` at the price `3`. -/
theorem virtualRevenue_δ3 {Q : ℝ → ℝ} (hQ3 : Q 3 = 1) :
    limitAtZero (revenueCurve δ3) * 1 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve δ3) q * Q (quantilePrice δ3 q) = 3 := by
  have hae : ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      rightSlope (revenueCurve δ3) q * Q (quantilePrice δ3 q) = 3 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ))] with q hq1 hq
    rw [rightSlope_δ3 ⟨hq.1, lt_of_le_of_ne hq.2 hq1⟩, quantilePrice_δ3 hq, hQ3, mul_one]
  rw [integral_congr_ae hae, limitAtZero_δ3]
  simp [Real.volume_real_Ioc_of_le zero_le_one]

theorem integral_δ3 {f : ℝ → ℝ} : ∫ t, f t ∂δ3 = f 3 := integral_dirac f 3

/-! ### The mechanism -/

noncomputable def Q (_ : ℝ) : ℝ := 1
noncomputable def P (t : ℝ) : ℝ := if t = 3 then 3 else 0

theorem not_isIncentiveCompatibleOn : ¬ ∀ b, IsIncentiveCompatibleOn Q P 0 b := by
  intro h
  have := h 3 0 ⟨le_rfl, by norm_num⟩ 3 ⟨by norm_num, le_rfl⟩
  norm_num [truthfulUtility, Q, P] at this

theorem hIC : ∀ s ∈ ({3} : Set ℝ), ∀ t ∈ ({3} : Set ℝ), t * Q s - P s ≤ truthfulUtility Q P t := by
  rintro s rfl t rfl; simp [truthfulUtility]

theorem hP : Integrable P δ3 := integrable_dirac (by simp)

theorem revenue : ∫ t, P t ∂δ3 = 3 := by rw [integral_δ3]; simp [P]

private theorem carrier_full : δ3 ({3} : Set ℝ)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton 3).compl]; simp [Set.indicator]

private theorem alloc_mem_carrier : ∀ t ∈ ({3} : Set ℝ), Q t ∈ Icc (0 : ℝ) 1 :=
  fun _ _ => by simp [Q]

private theorem ir_carrier : ∀ t ∈ ({3} : Set ℝ), 0 ≤ truthfulUtility Q P t :=
  fun t ht => by rw [ht]; simp [truthfulUtility, Q, P]

/-- The uncapped bound uses the quantile allocation, not the allocation evaluated at the quantile
price. Here its right side is exactly `3`. -/
example : (∫ t, P t ∂δ3) ≤ limitAtZero (revenueCurve δ3) * topAlloc δ3 Q +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve δ3) q * quantileAlloc δ3 Q q ∧
    limitAtZero (revenueCurve δ3) * topAlloc δ3 Q +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve δ3) q * quantileAlloc δ3 Q q = 3 := by
  refine ⟨integral_payment_le_virtualRevenue_support δ3_Iio_zero isRegular_δ3 carrier_full hIC
    alloc_mem_carrier ir_carrier hP, ?_⟩
  have hx := quantileAlloc_ae_eq δ3_Iio_zero (Q := Q) (P := fun _ => 0)
    (fun _ _ _ _ _ => by simp [truthfulUtility, Q]) (fun _ _ => by simp [Q])
  have heq : (∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve δ3) q * quantileAlloc δ3 Q q) =
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve δ3) q * Q (quantilePrice δ3 q) :=
    integral_congr_ae (by filter_upwards [hx] with q hq; rw [hq])
  rw [heq, limitAtZero_δ3, zero_mul, zero_add]
  simpa only [limitAtZero_δ3, zero_mul, zero_add] using virtualRevenue_δ3 (Q := Q) rfl

/-- The bound with a cap, evaluated at the quantile's price, is also tight. -/
example : ∫ t, P t ∂δ3 ≤ limitAtZero (revenueCurve δ3) * 1 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve δ3) q * Q (quantilePrice δ3 q) ∧
    ∫ t, P t ∂δ3 = limitAtZero (revenueCurve δ3) * 1 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve δ3) q * Q (quantilePrice δ3 q) := by
  refine ⟨integral_payment_le_virtualRevenue_support_of_le δ3_Iio_zero isRegular_δ3 carrier_full hIC
    alloc_mem_carrier ir_carrier hP
    zero_le_one (fun t _ => le_of_eq rfl), ?_⟩
  rw [revenue, virtualRevenue_δ3 rfl]

/-! ### Boundary: individual rationality on the carrier

Charging `4` at every report keeps the carrier pair `(3, 3)` truthful but gives type `3` the
utility `-1`. The revenue `4` exceeds the value `3` of the right side, so for this law and
allocation the bound fails once individual rationality on the carrier fails. -/

noncomputable def P4 (_ : ℝ) : ℝ := 4

example : (∀ s ∈ ({3} : Set ℝ), ∀ t ∈ ({3} : Set ℝ), t * Q s - P4 s ≤ truthfulUtility Q P4 t) ∧
    ¬ (0 ≤ truthfulUtility Q P4 3) ∧
    ¬ (∫ t, P4 t ∂δ3 ≤ limitAtZero (revenueCurve δ3) * 1 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve δ3) q * Q (quantilePrice δ3 q)) := by
  refine ⟨by rintro s rfl t rfl; simp [truthfulUtility], by norm_num [truthfulUtility, Q, P4], ?_⟩
  rw [integral_δ3, virtualRevenue_δ3 rfl]
  norm_num [P4]

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_payment_le_virtualRevenue_support_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_payment_le_virtualRevenue_support_of_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_payment_le_virtualRevenue_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_payment_le_virtualRevenue_support

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.levelProb_congr_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms levelProb_congr_ae

end MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueSupport
