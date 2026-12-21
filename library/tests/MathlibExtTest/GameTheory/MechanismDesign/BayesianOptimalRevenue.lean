/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BayesianOptimalRevenue
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope

/-! # Clients of the Bayesian optimal revenue

* **Two asymmetric buyers.** Buyer `0` has a value uniform on `[0, 2]`, and buyer `1` has the fixed
  value `1`.
  - Offering `3/2` to buyer `0` and then `1` to buyer `1` earns `9/8`.
  - Every admissible mechanism earns at most `9/8`. The proof uses the carrier given by
    `IsBayesianAdmissible.exists_isSupportAdmissible` and the ex ante relaxation with the curves
    `2 q (1 - q)` and `q`.
  - So the optimum is exactly `9/8`, attained by that sequential posted price.
  - Every common price earns at most `1`, and the price `1` earns exactly `1`. So anonymous pricing
    is strictly below the optimum here.
* **Countercontrol, the class.** In the same market, charging buyer `0` the fee `3` whatever the
  reports earns `3 > 9/8`. By the bound, it is not in the class.
* **The i.i.d. case.** For a common raw-regular law on `[0, ∞)`, the Bayesian optimum is the raw
  optimum. The Bulow–Klemperer sandwich of `BulowKlempererSandwich` then reads
  `AP_n ≤ OPT_n ≤ Vickrey_{n+1}` for the Bayesian optimum.
* **No bidders.** With `n = 0` every payment sum is `0`, so the optimum is `0`.
-/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
  (exAnteRevenue exAnteRevenue_le exAnteValues uniformRevenueCurve uniformRevenueCurve_le
    concaveOn_uniformRevenueCurve bddAbove_exAnteValues
    integral_sum_payment_le_exAnteRevenue_support)

namespace MathlibExtTest.GameTheory.MechanismDesign.BayesianOptimalRevenue

/-! ### The market: uniform on `[0, 2]` and the fixed value `1` -/

/-- The uniform law on `[0, 2]`. -/
noncomputable def unif2 : Measure ℝ := ENNReal.ofReal (1 / 2) • volume.restrict (Icc (0 : ℝ) 2)

instance : IsProbabilityMeasure unif2 := ⟨by
  rw [unif2, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num⟩

theorem unif2_real_Iio {c : ℝ} (h0 : 0 ≤ c) (h2 : c ≤ 2) : unif2.real (Iio c) = c / 2 := by
  have hs : Iio c ∩ Icc (0 : ℝ) 2 = Ico 0 c := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h3⟩; exact ⟨h3, h1, by linarith⟩
  rw [measureReal_def, unif2, smul_apply, Measure.restrict_apply measurableSet_Iio, hs,
    Real.volume_Ico, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal
      (by nlinarith)]
  ring

theorem unif2_real_Iio_of_two_lt {c : ℝ} (h2 : 2 < c) : unif2.real (Iio c) = 1 := by
  have hs : Iio c ∩ Icc (0 : ℝ) 2 = Icc 0 2 := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro ⟨h1, h3⟩; exact ⟨by linarith, h1, h3⟩
  rw [measureReal_def, unif2, smul_apply, Measure.restrict_apply measurableSet_Iio, hs,
    Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem unif2_real_Ici {c : ℝ} (h0 : 0 ≤ c) (h2 : c ≤ 2) : unif2.real (Ici c) = 1 - c / 2 := by
  have hs : Ici c ∩ Icc (0 : ℝ) 2 = Icc c 2 := by
    ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h0.trans h1, h3⟩
  rw [measureReal_def, unif2, smul_apply, Measure.restrict_apply measurableSet_Ici, hs,
    Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal
      (by nlinarith)]
  ring

theorem unif2_real_Ici_of_two_lt {c : ℝ} (h2 : 2 < c) : unif2.real (Ici c) = 0 := by
  have hs : Ici c ∩ Icc (0 : ℝ) 2 = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 _ h3; linarith
  rw [measureReal_def, unif2, smul_apply, Measure.restrict_apply measurableSet_Ici, hs]
  simp

theorem unif2_Iio_zero : unif2 (Iio 0) = 0 := by
  have hs : Iio (0 : ℝ) ∩ Icc 0 2 = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith
  rw [unif2, smul_apply, Measure.restrict_apply measurableSet_Iio, hs]
  simp

theorem dirac_one_real_Iio (c : ℝ) :
    (Measure.dirac (1 : ℝ)).real (Iio c) = if 1 < c then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  by_cases h : 1 < c <;> simp [Set.indicator, h]

theorem dirac_one_real_Ici (c : ℝ) :
    (Measure.dirac (1 : ℝ)).real (Ici c) = if c ≤ 1 then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : c ≤ 1 <;> simp [Set.indicator, h]

/-- The two buyers. -/
noncomputable def mkt : Fin 2 → Measure ℝ := ![unif2, Measure.dirac 1]

instance (i : Fin 2) : IsProbabilityMeasure (mkt i) := by
  fin_cases i
  · change IsProbabilityMeasure unif2; infer_instance
  · change IsProbabilityMeasure (Measure.dirac (1 : ℝ)); infer_instance

theorem mkt_Iio_zero : ∀ i, mkt i (Iio 0) = 0 := by
  intro i
  fin_cases i
  · exact unif2_Iio_zero
  · change Measure.dirac (1 : ℝ) (Iio 0) = 0
    simp [Measure.dirac_apply' _ measurableSet_Iio]

/-! ### The optimum is `9/8`, attained by a sequential posted price -/

/-- Offer `3/2` to buyer `0` first, then `1` to buyer `1`: revenue
`(3/2)(1/4) + 1 · 1 · (3/4) = 9/8`. -/
theorem spm_revenue : sequentialPostedPriceRevenue mkt 1 ![3 / 2, 1] = 9 / 8 := by
  rw [sequentialPostedPriceRevenue_eq, Fin.sum_univ_two]
  have hf0 : Finset.univ.filter (fun j : Fin 2 => (1 : Equiv.Perm (Fin 2)).symm j <
      (1 : Equiv.Perm (Fin 2)).symm 0) = ∅ := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 => (1 : Equiv.Perm (Fin 2)).symm j <
      (1 : Equiv.Perm (Fin 2)).symm 1) = {0} := by decide
  rw [hf0, hf1, Finset.prod_empty, Finset.prod_singleton]
  change 3 / 2 * (unif2.real (Ici (3 / 2)) * 1) +
    1 * ((Measure.dirac (1 : ℝ)).real (Ici 1) * unif2.real (Iio (3 / 2))) = 9 / 8
  rw [unif2_real_Ici (by norm_num) (by norm_num), dirac_one_real_Ici,
    unif2_real_Iio (by norm_num) (by norm_num)]
  norm_num

/-- The revenue curves `2 q (1 - q)` (uniform on `[0, 2]`) and `q` (the fixed value `1`). -/
noncomputable def curves : Fin 2 → ℝ → ℝ := ![fun q => 2 * uniformRevenueCurve q, fun q => q]

theorem curves_concave : ∀ i, ConcaveOn ℝ (Icc 0 1) (curves i) := by
  intro i
  fin_cases i
  · exact concaveOn_uniformRevenueCurve.smul (by norm_num : (0 : ℝ) ≤ 2)
  · exact concaveOn_id (convex_Icc 0 1)

theorem curves_majorize : ∀ i c, 0 ≤ c → ∀ q ∈ Icc (0 : ℝ) 1, q ≤ (mkt i).real (Ici c) →
    c * q ≤ curves i q := by
  intro i c hc q hq hqc
  fin_cases i
  · change q ≤ unif2.real (Ici c) at hqc
    change c * q ≤ 2 * uniformRevenueCurve q
    unfold uniformRevenueCurve
    rcases le_or_gt c 2 with h2 | h2
    · rw [unif2_real_Ici hc h2] at hqc
      nlinarith [hq.1]
    · rw [unif2_real_Ici_of_two_lt h2] at hqc
      have : q = 0 := le_antisymm hqc hq.1
      subst this; norm_num
  · change q ≤ (Measure.dirac (1 : ℝ)).real (Ici c) at hqc
    change c * q ≤ q
    rw [dirac_one_real_Ici] at hqc
    split_ifs at hqc with h1
    · nlinarith [hq.1]
    · have : q = 0 := le_antisymm hqc hq.1
      subst this; norm_num

theorem exAnte_le : exAnteRevenue curves ≤ 9 / 8 := by
  refine exAnteRevenue_le fun q hq => ?_
  have h0 := hq.1 0
  have h1 := hq.1 1
  have hs := hq.2
  rw [Fin.sum_univ_two] at hs ⊢
  change 2 * uniformRevenueCurve (q 0) + q 1 ≤ 9 / 8
  unfold uniformRevenueCurve
  nlinarith [sq_nonneg (q 0 - 1 / 4)]

/-- **Every admissible mechanism earns at most `9/8`.** -/
theorem admissible_le {p x : (Fin 2 → ℝ) → Fin 2 → ℝ} (hM : IsBayesianAdmissible mkt p x) :
    ∫ t, ∑ i, x t i ∂Measure.pi mkt ≤ 9 / 8 := by
  obtain ⟨S, hS⟩ := hM.exists_isSupportAdmissible mkt_Iio_zero
  have hbdd : BddAbove (exAnteValues curves) := bddAbove_exAnteValues fun i => by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    fin_cases i
    · change 2 * uniformRevenueCurve q ≤ 1
      linarith [uniformRevenueCurve_le q]
    · exact hq.2
  exact (integral_sum_payment_le_exAnteRevenue_support mkt mkt_Iio_zero hS.carrier
    hS.measurable_alloc hS.alloc_mem_Icc hS.alloc_sum_le_one hS.integrable_pay hS.bic_support
    hS.ir_support curves_concave curves_majorize hbdd).trans exAnte_le

/-- In the asymmetric market the optimum is attained, not just approached. -/
theorem greatest_mkt_revenue :
    IsGreatest {w | ∃ p x, IsBayesianAdmissible mkt p x ∧
      ∫ t, ∑ i, x t i ∂Measure.pi mkt = w} (9 / 8) := by
  constructor
  · refine ⟨_, _, sequentialPostedPrice_isBayesianAdmissible mkt mkt_Iio_zero 1
      (r := ![3 / 2, 1]) (fun i => by fin_cases i <;> norm_num), ?_⟩
    exact spm_revenue
  · rintro _ ⟨p, x, hM, rfl⟩
    exact admissible_le hM

theorem mkt_optimum : bayesianOptimalRevenue mkt = ENNReal.ofReal (9 / 8) :=
  bayesianOptimalRevenue_eq_of_isLUB greatest_mkt_revenue.isLUB

/-! ### Anonymous pricing is strictly below the optimum here -/

theorem receipt_le_one {c : ℝ} (hc : 0 ≤ c) :
    ∫ v, anonymousReceipt c v ∂Measure.pi mkt ≤ 1 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
  change c * (1 - unif2.real (Iio c) * (Measure.dirac (1 : ℝ)).real (Iio c)) ≤ 1
  rw [dirac_one_real_Iio]
  split_ifs with h1
  · rcases le_or_gt c 2 with h2 | h2
    · rw [unif2_real_Iio hc h2]
      nlinarith [sq_nonneg (c - 1)]
    · rw [unif2_real_Iio_of_two_lt h2]
      norm_num
  · have := not_lt.1 h1
    linarith

theorem receipt_one : ∫ v, anonymousReceipt 1 v ∂Measure.pi mkt = 1 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
  change 1 * (1 - unif2.real (Iio 1) * (Measure.dirac (1 : ℝ)).real (Iio 1)) = 1
  rw [dirac_one_real_Iio]
  norm_num

theorem mkt_ap : anonymousPricingBenchmark mkt = ENNReal.ofReal 1 := by
  refine le_antisymm ((anonymousPricingBenchmark_le_iff mkt).2 fun c hc =>
    ENNReal.ofReal_le_ofReal (receipt_le_one hc)) ?_
  have h := ofReal_integral_anonymousReceipt_le_benchmark mkt (zero_le_one : (0 : ℝ) ≤ 1)
  rwa [receipt_one] at h

example : anonymousPricingBenchmark mkt < bayesianOptimalRevenue mkt ∧
    sequentialPostedPriceBenchmark mkt = bayesianOptimalRevenue mkt := by
  refine ⟨?_, le_antisymm (sequentialPostedPriceBenchmark_le_bayesianOptimalRevenue mkt
    mkt_Iio_zero) ?_⟩
  · rw [mkt_ap, mkt_optimum, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  · rw [mkt_optimum, ← spm_revenue]
    exact (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt mkt 1
      (fun i => by fin_cases i <;> norm_num)).trans (sequentialPostedPriceBenchmarkAt_le mkt 1)

/-! ### Countercontrol: an entry fee above the optimum is not in the class -/

example : ¬ IsBayesianAdmissible mkt (fun _ _ => 0) (fun _ i => if i = 0 then 3 else 0) := by
  intro hM
  have h := admissible_le hM
  simp at h
  norm_num at h

/-! ### The i.i.d. case and no bidders -/

example {n : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] (h0 : ν (Iio 0) = 0)
    (hr : IsRegular ν) :
    anonymousPricingBenchmark (fun _ : Fin n => ν) ≤ bayesianOptimalRevenue (fun _ : Fin n => ν) ∧
      bayesianOptimalRevenue (fun _ : Fin n => ν) ≤
        ENNReal.ofReal (∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin (n + 1) => ν)) := by
  rw [bayesianOptimalRevenue_const]
  exact BulowKlemperer.anonymousPricingBenchmark_le_rawOptimalRevenue_le_vickrey h0 hr

example (ν : Fin 0 → Measure ℝ) : bayesianOptimalRevenue ν = 0 :=
  le_antisymm (bayesianOptimalRevenue_le fun _ _ _ => by simp) bot_le

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.bayesianOptimalRevenue_eq_of_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bayesianOptimalRevenue_eq_of_isLUB


/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousPricingBenchmark_le_bayesianOptimalRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms anonymousPricingBenchmark_le_bayesianOptimalRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceBenchmark_le_bayesianOptimalRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sequentialPostedPriceBenchmark_le_bayesianOptimalRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.bayesianOptimalRevenue_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bayesianOptimalRevenue_const

end MathlibExtTest.GameTheory.MechanismDesign.BayesianOptimalRevenue
