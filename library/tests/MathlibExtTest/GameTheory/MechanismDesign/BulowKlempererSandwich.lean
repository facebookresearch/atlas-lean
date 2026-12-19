/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BulowKlempererSandwich
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope
public import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing
public import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve
public import MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing

/-! # Clients of the anonymous-pricing / optimum / one-more-bidder sandwich

* **One uniform bidder, exact values.** For `ν` uniform on `[0, 1]` and `n = 1`:
  - every mechanism of `IsRawAdmissible ν 1` earns at most `1/4`. The proof uses the single-agent
    revenue-curve bound on the carrier of truthful, individually rational types, with the curve
    `q (1 - q) ≤ 1/4`;
  - the price `1/2` earns exactly `1/4`.
  So `AP_1 = OPT_1 = 1/4`, strictly below the two-bidder second price `Vickrey_2 = 1/3`.
* **Atom at the price, equality.** For the point mass at `2` and `n = 1`, the price `2` sells
  surely (a tie buys) and `Vickrey_2 = 2`, so `AP_1 = OPT_1 = 2`.
* **Countercontrol, the class.** At the same point mass, charging `3` whatever the report earns
  `3 > 2`. By the sandwich, this rule is not in the class.
* **Countercontrol, regularity.** For the law with atoms `0` (mass `3/4`) and `4` (mass `1/4`),
  one bidder at price `4` earns `1` while two bidders without a reserve earn `1/4`. The sandwich
  conclusion fails, so the law is not regular.
* `#guard_msgs` axiom checks for the sandwich, the class membership and the uniform clients.
-/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
  (interimAlloc interimPayment truthfulUtility)
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
  (exAnteRevenue exAnteRevenue_le uniformRevenueCurve uniformRevenueCurve_le
    concaveOn_uniformRevenueCurve bddAbove_exAnteValues
    integral_sum_payment_le_exAnteRevenue_support)
open MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererSandwich

/-! ### One uniform bidder: `AP_1 = OPT_1 = 1/4 < 1/3 = Vickrey_2` -/

theorem uniform_price_half :
    ∫ v, anonymousReceipt (1 / 2) v ∂Measure.pi (fun _ : Fin 1 => unif) = 1 / 4 := by
  have hset : Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one, measureReal_def,
    Measure.restrict_apply measurableSet_Iio, hset, Real.volume_Ico]
  norm_num

/-- For the uniform law the curve `q (1 - q)` dominates every posted-price point
`c q ≤ R q` with `q ≤ Pr[V ≥ c]`. -/
theorem uniform_curve_majorizes (c : ℝ) (hc : 0 ≤ c) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1)
    (hqc : q ≤ unif.real (Ici c)) : c * q ≤ uniformRevenueCurve q := by
  unfold uniformRevenueCurve
  rcases le_or_gt c 1 with h1 | h1
  · have h := acceptProb_unif_of_mem hc h1
    unfold acceptProb at h
    rw [h] at hqc
    nlinarith [hq.1]
  · have h := acceptProb_unif_of_one_lt h1
    unfold acceptProb at h
    rw [h] at hqc
    have : q = 0 := le_antisymm hqc hq.1
    subst this; norm_num

/-- **Every admissible one-bidder mechanism earns at most `1/4` at the uniform law.** The types
that are truthful against every nonnegative report and individually rational carry the law, so
the single-agent revenue-curve bound applies with the curve `q (1 - q)`. -/
theorem uniform_admissible_le_quarter {p x : (Fin 1 → ℝ) → Fin 1 → ℝ}
    (hM : IsRawAdmissible unif 1 p x) :
    ∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin 1 => unif) ≤ 1 / 4 := by
  set μ := Measure.pi (fun _ : Fin 1 => unif)
  let S : Fin 1 → Set ℝ := fun i => {t | 0 ≤ t ∧
    (∀ s, 0 ≤ s → t * interimAlloc μ p i s - interimPayment μ x i s ≤
      truthfulUtility (interimAlloc μ p i) (interimPayment μ x i) t) ∧
    0 ≤ truthfulUtility (interimAlloc μ p i) (interimPayment μ x i) t}
  have hpos : ∀ᵐ t ∂unif, 0 ≤ t := by
    rw [ae_iff]
    have he : {t : ℝ | ¬ 0 ≤ t} = Iio 0 := by ext t; simp
    rw [he]; exact unif_Iio_zero
  have hS : ∀ i, unif (S i)ᶜ = 0 := fun i => by
    have h : ∀ᵐ t ∂unif, t ∈ S i := by
      filter_upwards [hpos, hM.bic i, hM.ir i] with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact ae_iff.1 h
  have hbdd : BddAbove (ExAnteRelaxation.exAnteValues fun _ : Fin 1 => uniformRevenueCurve) :=
    bddAbove_exAnteValues fun _ => ⟨1 / 4, by
      rintro _ ⟨q, _, rfl⟩; exact uniformRevenueCurve_le q⟩
  have h := integral_sum_payment_le_exAnteRevenue_support (fun _ : Fin 1 => unif)
    (fun _ => unif_Iio_zero) hS hM.measurable_alloc hM.alloc_mem hM.sum_alloc_le
    hM.integrable_pay (fun i s hs t ht => ht.2.1 s hs.1) (fun i t ht => ht.2.2)
    (R := fun _ => uniformRevenueCurve) (fun _ => concaveOn_uniformRevenueCurve)
    (fun _ c hc q hq hqc => uniform_curve_majorizes c hc q hq hqc) hbdd
  refine h.trans (exAnteRevenue_le fun q _ => ?_)
  rw [Fin.sum_univ_one]
  exact uniformRevenueCurve_le _

/-- **Exact values for one uniform bidder.** The best common price and the optimum of the
raw-admissible class both equal `1/4`, and two bidders with no reserve earn `1/3`. -/
theorem uniform_one_exact :
    anonymousPricingBenchmark (fun _ : Fin 1 => unif) = ENNReal.ofReal (1 / 4) ∧
      rawOptimalRevenue unif 1 = ENNReal.ofReal (1 / 4) ∧
      ∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => unif) = 1 / 3 := by
  have hs := anonymousPricingBenchmark_le_rawOptimalRevenue_le_vickrey (n := 1) unif_Iio_zero
    isRegular_unif
  have hlo : ENNReal.ofReal (1 / 4) ≤ anonymousPricingBenchmark (fun _ : Fin 1 => unif) := by
    have h := ofReal_integral_anonymousReceipt_le_benchmark (fun _ : Fin 1 => unif)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [uniform_price_half] at h
  have hup : rawOptimalRevenue unif 1 ≤ ENNReal.ofReal (1 / 4) :=
    rawOptimalRevenue_le fun _ _ hM => ENNReal.ofReal_le_ofReal (uniform_admissible_le_quarter hM)
  exact ⟨le_antisymm (hs.1.trans hup) hlo, le_antisymm hup (hlo.trans hs.1),
    integral_vickreyPrice_uniformTwo⟩

/-- The optimum with one uniform bidder is strictly below the second price with two. -/
example : rawOptimalRevenue unif 1 <
    ENNReal.ofReal (∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => unif)) := by
  obtain ⟨-, hopt, hv⟩ := uniform_one_exact
  rw [hopt, hv, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-! ### A point mass at the price: `AP_1 = OPT_1 = Vickrey_2 = 2` -/

theorem dirac_two_Iio_zero : Measure.dirac (2 : ℝ) (Iio 0) = 0 := by simp

-- The true-type quantifier in `IsRawAdmissible` can ignore the type `1` under the point mass
-- at `2`. It must not be read as a quantifier over every nonnegative real type. This is about
-- the class fields, not a failure of pointwise truthfulness for posted prices.
example : (∀ᵐ t ∂(Measure.dirac (2 : ℝ)), t ≠ 1) ∧ ¬ (∀ t : ℝ, 0 ≤ t → t ≠ 1) := by
  constructor
  · have h : ∀ᵐ t ∂(Measure.dirac (2 : ℝ)), t ∈ ({2} : Set ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [h] with t ht
    rw [show t = 2 from ht]
    norm_num
  · exact fun h => h 1 zero_le_one rfl

theorem dirac_two_price :
    ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) = 2 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iio]
  simp

theorem dirac_two_vickrey :
    ∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => Measure.dirac (2 : ℝ)) = 2 := by
  have hdir : ∀ᵐ t ∂(Measure.dirac (2 : ℝ)), t ∈ ({2} : Set ℝ) := by
    rw [ae_iff]
    simp
  have htwo := ae_forall_mem (m := 2) (Measure.dirac (2 : ℝ)) hdir
  have he : (fun t : Fin 2 → ℝ => vickreyPrice t)
      =ᵐ[Measure.pi fun _ : Fin 2 => Measure.dirac (2 : ℝ)] fun _ => 2 := by
    filter_upwards [htwo] with t ht
    rw [vickreyPrice_finTwo, show t 0 = 2 from ht 0, show t 1 = 2 from ht 1, min_self]
  rw [integral_congr_ae he]
  simp

example :
    anonymousPricingBenchmark (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) = ENNReal.ofReal 2 ∧
    rawOptimalRevenue (Measure.dirac (2 : ℝ)) 1 = ENNReal.ofReal 2 := by
  have hs := anonymousPricingBenchmark_le_rawOptimalRevenue_le_vickrey (n := 1)
    dirac_two_Iio_zero (isRegular_dirac 2)
  rw [dirac_two_vickrey] at hs
  have hlo :
      ENNReal.ofReal 2 ≤ anonymousPricingBenchmark (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) := by
    have h := ofReal_integral_anonymousReceipt_le_benchmark (fun _ : Fin 1 => Measure.dirac (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 2)
    rwa [dirac_two_price] at h
  exact ⟨le_antisymm (hs.1.trans hs.2) hlo, le_antisymm hs.2 (hlo.trans hs.1)⟩

/-! ### Countercontrol: an entry fee above the value is not in the class -/

example : ¬ IsRawAdmissible (Measure.dirac (2 : ℝ)) 1 (fun _ _ => 0) (fun _ _ => 3) := by
  intro hM
  have h := (anonymousPricingBenchmark_le_rawOptimalRevenue_le_vickrey (n := 1)
    dirac_two_Iio_zero (isRegular_dirac 2)).2
  have hle := (ofReal_integral_le_rawOptimalRevenue hM).trans h
  rw [dirac_two_vickrey, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  simp at hle
  norm_num at hle

/-! ### Countercontrol: regularity cannot be dropped

The law `twoAtom` (value `0` with probability `3/4`, `4` with probability `1/4`) lives on
`[0, ∞)`. One bidder facing the price `4` earns `1`, while two bidders without a reserve earn
`4 · (1/4)² = 1/4`, so the conclusion of the sandwich fails for it; by the sandwich theorem it is
therefore not regular (the same law is shown irregular directly in the `ThresholdChordPricing`
tests). -/

/-- Value `0` with probability `3/4` and `4` with probability `1/4`. -/
noncomputable def twoAtom : Measure ℝ :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 4

instance : IsProbabilityMeasure twoAtom := ⟨by
  rw [twoAtom, add_apply, smul_apply, smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

theorem twoAtom_apply {s : Set ℝ} (hs : MeasurableSet s) :
    twoAtom s = ENNReal.ofReal (3 / 4) * s.indicator 1 0 +
      ENNReal.ofReal (1 / 4) * s.indicator 1 4 := by
  rw [twoAtom, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]

theorem twoAtom_Iio_zero : twoAtom (Iio 0) = 0 := by
  rw [twoAtom_apply measurableSet_Iio]
  simp [Set.indicator, show ¬ ((4 : ℝ) < 0) by norm_num]

theorem twoAtom_support : ∀ᵐ t ∂twoAtom, t ∈ ({0, 4} : Set ℝ) := by
  rw [ae_iff]
  have hm : MeasurableSet {a : ℝ | ¬ a ∈ ({0, 4} : Set ℝ)} :=
    ((Set.toFinite ({0, 4} : Set ℝ)).measurableSet).compl
  rw [twoAtom_apply hm]
  simp [Set.indicator]

theorem twoAtom_price_four :
    ∫ v, anonymousReceipt 4 v ∂Measure.pi (fun _ : Fin 1 => twoAtom) = 1 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one, measureReal_def,
    twoAtom_apply measurableSet_Iio]
  simp only [Set.indicator, mem_Iio, Pi.one_apply]
  norm_num

theorem twoAtom_vickrey :
    ∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => twoAtom) = 1 / 4 := by
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin 2 => Ici (4 : ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ici
  have he : (fun t : Fin 2 → ℝ => vickreyPrice t)
      =ᵐ[Measure.pi fun _ : Fin 2 => twoAtom]
        (Set.univ.pi fun _ : Fin 2 => Ici (4 : ℝ)).indicator fun _ => 4 := by
    filter_upwards [ae_forall_mem (m := 2) twoAtom twoAtom_support] with t ht
    rw [vickreyPrice_finTwo]
    have hmem : t ∈ (Set.univ.pi fun _ : Fin 2 => Ici (4 : ℝ)) ↔ 4 ≤ t 0 ∧ 4 ≤ t 1 := by
      simp only [Set.mem_univ_pi, mem_Ici, Fin.forall_fin_two]
    obtain h0 | h0 : t 0 = 0 ∨ t 0 = 4 := by simpa using ht 0
    all_goals obtain h1 | h1 : t 1 = 0 ∨ t 1 = 4 := by simpa using ht 1
    all_goals
      by_cases hm : t ∈ (Set.univ.pi fun _ : Fin 2 => Ici (4 : ℝ))
      · rw [Set.indicator_of_mem hm]
        rw [hmem, h0, h1] at hm
        rw [h0, h1]
        first | (norm_num at hm; done) | norm_num
      · rw [Set.indicator_of_notMem hm]
        rw [hmem, h0, h1] at hm
        rw [h0, h1]
        first | (norm_num at hm; done) | norm_num
  rw [integral_congr_ae he, integral_indicator_const _ hbox, measureReal_def, Measure.pi_pi,
    Fin.prod_univ_two, twoAtom_apply measurableSet_Ici]
  simp only [Set.indicator, mem_Ici, Pi.one_apply]
  norm_num

theorem twoAtom_sandwich_fails :
    ¬ (anonymousPricingBenchmark (fun _ : Fin 1 => twoAtom) ≤ rawOptimalRevenue twoAtom 1 ∧
      rawOptimalRevenue twoAtom 1 ≤
        ENNReal.ofReal (∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => twoAtom))) := by
  rintro ⟨h1, h2⟩
  have hap : ENNReal.ofReal 1 ≤ anonymousPricingBenchmark (fun _ : Fin 1 => twoAtom) := by
    have h := ofReal_integral_anonymousReceipt_le_benchmark (fun _ : Fin 1 => twoAtom)
      (by norm_num : (0 : ℝ) ≤ 4)
    rwa [twoAtom_price_four] at h
  rw [twoAtom_vickrey] at h2
  have h := (hap.trans h1).trans h2
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
  norm_num at h

/-- The law lives on `[0, ∞)`, so the failing hypothesis of the sandwich is regularity. -/
example : twoAtom (Iio 0) = 0 ∧ ¬ IsRegular twoAtom :=
  ⟨twoAtom_Iio_zero, fun hr =>
    twoAtom_sandwich_fails
      (anonymousPricingBenchmark_le_rawOptimalRevenue_le_vickrey twoAtom_Iio_zero hr)⟩

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.anonymousPricingBenchmark_le_rawOptimalRevenue_le_vickrey' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms anonymousPricingBenchmark_le_rawOptimalRevenue_le_vickrey

/--
info: 'MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.isRawAdmissible_sequentialPostedPrice_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isRawAdmissible_sequentialPostedPrice_const

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererSandwich.0.MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererSandwich.uniform_admissible_le_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_admissible_le_quarter

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererSandwich.0.MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererSandwich.uniform_one_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_one_exact

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererSandwich.0.MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererSandwich.twoAtom_sandwich_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoAtom_sandwich_fails

end MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererSandwich
