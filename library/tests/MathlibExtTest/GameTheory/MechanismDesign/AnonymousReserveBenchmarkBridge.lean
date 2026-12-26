/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveBenchmarkBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the anonymous-reserve benchmark bridge

* Two independent bidders with point-mass values `1` and `2`: both benchmarks computed directly
  (`2` and `ofReal 2`), and they agree with the bridge; a false price/receipt identity fails.
* Two independent bidders with value `0`: both benchmarks are genuinely `0` (every receipt is `0`).
* Control: a correlated joint law with the same marginals as an independent pair has a strictly
  smaller real benchmark than the extended benchmark of the product of those marginals.
* One bidder with value `4 ^ k` with probability `2⁻¹ ^ (k + 1)`: every reserve revenue is
  finite, but the revenue at reserve `4 ^ k` is at least `2 ^ k / 2`, so the extended benchmark is
  `⊤` and the real benchmark is `0` by convention, computed both directly and through the bridge.
  Its receipts are integrable at every reserve; this is not an example of nonintegrable receipts.
-/

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousReserveBenchmarkBridge

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ### Two independent point-mass bidders with different values -/

noncomputable def μpt : Fin 2 → Measure ℝ := ![Measure.dirac 1, Measure.dirac 2]

instance (i : Fin 2) : IsProbabilityMeasure (μpt i) := by
  fin_cases i <;> simp [μpt] <;> infer_instance

def b0 : Fin 2 → ℝ := ![1, 2]

theorem pi_μpt : Measure.pi μpt = Measure.dirac b0 := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Fin.prod_univ_two]
  simp only [μpt, b0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Measure.dirac_apply' _ (hs 0), Measure.dirac_apply' _ (hs 1)]
  by_cases h0 : (1 : ℝ) ∈ s 0 <;> by_cases h1 : (2 : ℝ) ∈ s 1 <;>
    simp [Set.indicator, Fin.forall_fin_two, h0, h1]

theorem receipt_b0 (r : ℝ) : reserveReceipt r b0 = if r ≤ 2 then max r 1 else 0 := by
  rw [reserveReceipt_finTwo]
  norm_num [b0]

theorem receipt_b0_le {r : ℝ} : reserveReceipt r b0 ≤ 2 := by
  rw [receipt_b0]; split_ifs with h
  · exact max_le h (by norm_num)
  · norm_num

/-- #19290's benchmark at the product law is `2` (attained at reserve `2`). -/
theorem joint_value : PersonalizedReserve.anonymousReserveBenchmark (Measure.pi μpt) = 2 := by
  unfold PersonalizedReserve.anonymousReserveBenchmark
  have he (ρ : {ρ : ℝ // 0 ≤ ρ}) :
      PersonalizedReserve.eagerReserveRevenue (Measure.pi μpt) (fun _ => (ρ : ℝ)) =
        reserveReceipt (ρ : ℝ) b0 := by
    rw [← PersonalizedReserve.integral_reserveReceipt_eq ρ.2, pi_μpt, integral_dirac]
  simp_rw [he]
  letI : Nonempty {ρ : ℝ // 0 ≤ ρ} := ⟨⟨0, le_rfl⟩⟩
  refine le_antisymm (ciSup_le fun ρ => receipt_b0_le) ?_
  refine le_trans (le_of_eq ?_) (le_ciSup ⟨2, ?_⟩ (⟨2, by norm_num⟩ : {ρ : ℝ // 0 ≤ ρ}))
  · rw [receipt_b0]; norm_num
  · rintro _ ⟨ρ, rfl⟩; exact receipt_b0_le

/-- #19319's benchmark is `ofReal 2`, computed directly (not through the bridge). -/
theorem product_value : SingleItemPricing.anonymousReserveBenchmark μpt = ENNReal.ofReal 2 := by
  unfold SingleItemPricing.anonymousReserveBenchmark anonymousReserveRevenue
  simp_rw [pi_μpt, lintegral_dirac]
  refine le_antisymm (iSup₂_le fun r _ => ENNReal.ofReal_le_ofReal receipt_b0_le) ?_
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun r (_ : r ∈ Ici (0 : ℝ)) =>
    ENNReal.ofReal (reserveReceipt r b0)) 2 (by norm_num : (2 : ℝ) ∈ Ici 0))
  rw [receipt_b0]; norm_num

/-- The two computed values agree with the bridge. -/
example : PersonalizedReserve.anonymousReserveBenchmark (Measure.pi μpt) =
    (SingleItemPricing.anonymousReserveBenchmark μpt).toReal := by
  rw [joint_value, product_value, ENNReal.toReal_ofReal (by norm_num)]

example : PersonalizedReserve.anonymousReserveBenchmark (Measure.pi μpt) =
    (SingleItemPricing.anonymousReserveBenchmark μpt).toReal :=
  PersonalizedReserve.anonymousReserveBenchmark_pi_eq_toReal μpt

/-- A false price/receipt identity fails: at reserve and price `1/2` the reserve auction collects
`1` (second bid) while the posted price collects `1/2`. -/
theorem price_ne_receipt : reserveReceipt (1 / 2) b0 ≠ anonymousReceipt (1 / 2) b0 := by
  rw [receipt_b0, anonymousReceipt]
  have : ∃ i, (1 / 2 : ℝ) ≤ b0 i := ⟨0, by norm_num [b0]⟩
  simp only [this, ite_true]
  norm_num

/-- The benchmark is not the posted-price value at the same instance's lowest bid. -/
theorem joint_value_ne_one :
    PersonalizedReserve.anonymousReserveBenchmark (Measure.pi μpt) ≠ 1 := by
  rw [joint_value]; norm_num


/-! ### Control: a correlated joint law with the same marginals

`ν` puts mass `1/2` on `(0, 0)` and on `(1, 1)`; each marginal is `μ0 = (δ₀ + δ₁)/2`. The joint
benchmark of `ν` is at most `1/2`, while the product of the marginals has extended benchmark at
least `3/4`. So the bridge needs the product law, not only the marginals. -/

noncomputable def μ0 : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure μ0 := ⟨by
  simp only [μ0, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

noncomputable def ν : Measure (Fin 2 → ℝ) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac ![0, 0] + Measure.dirac ![1, 1])

theorem ν_map_eval (i : Fin 2) : ν.map (fun b => b i) = μ0 := by
  have hm : Measurable fun b : Fin 2 → ℝ => b i := measurable_pi_apply i
  unfold ν μ0
  rw [Measure.map_smul, Measure.map_add _ _ hm, Measure.map_dirac' hm, Measure.map_dirac' hm]
  all_goals first | exact hm.aemeasurable | (fin_cases i <;> simp)

theorem receipt_le_highest {r : ℝ} (hr : 0 ≤ r) (b : Fin 2 → ℝ) :
    reserveReceipt r b ≤ highestBid b := by
  rw [reserveReceipt_eq_ite hr]
  split_ifs with h
  · exact max_le h (secondHighestBid_le_highestBid b)
  · exact NNReal.coe_nonneg _

theorem integrable_dirac' {a : Fin 2 → ℝ} {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) :
    Integrable f (Measure.dirac a) :=
  ⟨hf.aestronglyMeasurable, by simp [HasFiniteIntegral, lintegral_dirac' a hf.eNorm]⟩

theorem joint_benchmark_le : PersonalizedReserve.anonymousReserveBenchmark ν ≤ 1 / 2 := by
  unfold PersonalizedReserve.anonymousReserveBenchmark
  letI : Nonempty {ρ : ℝ // 0 ≤ ρ} := ⟨⟨0, le_rfl⟩⟩
  refine ciSup_le fun ρ => ?_
  rw [← PersonalizedReserve.integral_reserveReceipt_eq ρ.2]
  have hm := measurable_reserveReceipt (n := 2) ρ.2
  have hh : Measurable (highestBid (ι := Fin 2)) := measurable_highestBid
  calc ∫ t, reserveReceipt (ρ : ℝ) t ∂ν ≤ ∫ t, highestBid t ∂ν := by
        refine integral_mono ?_ ?_ (receipt_le_highest ρ.2)
        · exact ((integrable_dirac' hm).add_measure (integrable_dirac' hm)).smul_measure
            (by simp)
        · exact ((integrable_dirac' hh).add_measure (integrable_dirac' hh)).smul_measure
            (by simp)
    _ = 1 / 2 := by
        rw [ν, integral_smul_measure, integral_add_measure (integrable_dirac' hh)
          (integrable_dirac' hh), integral_dirac' _ _ hh.stronglyMeasurable,
          integral_dirac' _ _ hh.stronglyMeasurable]
        have h0 : highestBid (![0, 0] : Fin 2 → ℝ) = 0 := by simp [highestBid]
        have h1 : highestBid (![1, 1] : Fin 2 → ℝ) = 1 := by
          simp only [highestBid]
          rw [show (Finset.univ.sup fun i => ((![1, 1] : Fin 2 → ℝ) i).toNNReal) = 1 from
            le_antisymm (Finset.sup_le fun i _ => by fin_cases i <;> simp)
              (le_trans (by simp) (Finset.le_sup (f := fun i => ((![1, 1] : Fin 2 → ℝ) i).toNNReal)
                (Finset.mem_univ 0)))]
          simp
        rw [h0, h1]
        norm_num

theorem μ0_Iio_one : μ0 (Iio 1) = 2⁻¹ := by
  simp [μ0, Measure.dirac_apply' _ measurableSet_Iio]

/-- The product of the same marginals has extended benchmark at least `3/4` (reserve `1`). -/
theorem product_benchmark_ge :
    ENNReal.ofReal (3 / 4) ≤ SingleItemPricing.anonymousReserveBenchmark (fun _ : Fin 2 => μ0) := by
  refine le_trans ?_ (anonymousReserveRevenue_le_benchmark (fun _ : Fin 2 => μ0) zero_le_one)
  rw [anonymousReserveRevenue_eq (fun _ : Fin 2 => μ0) zero_le_one]
  refine le_trans ?_ le_self_add
  rw [pi_le_highestBid (fun _ : Fin 2 => μ0) zero_lt_one, Fin.prod_univ_two, μ0_Iio_one,
    ENNReal.ofReal_one, one_mul]
  rw [show (3 / 4 : ℝ) = 1 - 2⁻¹ * 2⁻¹ by norm_num, ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]

/-- **Control.** At the correlated `ν` (same marginals as `μ0`), the joint benchmark of #19290 is
strictly below the extended benchmark of the product of those marginals. -/
theorem joint_ne_product :
    ENNReal.ofReal (PersonalizedReserve.anonymousReserveBenchmark ν) <
      SingleItemPricing.anonymousReserveBenchmark (fun _ : Fin 2 => μ0) :=
  lt_of_le_of_lt (ENNReal.ofReal_le_ofReal joint_benchmark_le)
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
      product_benchmark_ge)


/-! ### Genuine zero revenue: two bidders with value `0` -/

noncomputable def μz : Fin 2 → Measure ℝ := fun _ => Measure.dirac 0

instance (i : Fin 2) : IsProbabilityMeasure (μz i) := by
  simp only [μz]; infer_instance

theorem pi_μz : Measure.pi μz = Measure.dirac 0 := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Fin.prod_univ_two]
  simp only [μz, Measure.dirac_apply' _ (hs 0), Measure.dirac_apply' _ (hs 1)]
  by_cases h0 : (0 : ℝ) ∈ s 0 <;> by_cases h1 : (0 : ℝ) ∈ s 1 <;>
    simp [Set.indicator, Fin.forall_fin_two, h0, h1]

theorem receipt_zero_profile (r : ℝ) : reserveReceipt r (0 : Fin 2 → ℝ) = 0 := by
  rw [reserveReceipt_finTwo]
  norm_num

/-- Every receipt is `0`, so the extended benchmark is genuinely `0`. -/
theorem product_value_zero : SingleItemPricing.anonymousReserveBenchmark μz = 0 := by
  unfold SingleItemPricing.anonymousReserveBenchmark anonymousReserveRevenue
  simp_rw [pi_μz, lintegral_dirac]
  exact le_antisymm (iSup₂_le fun r _ => by rw [receipt_zero_profile r]; simp) bot_le

/-- The real benchmark is `0` as well, and the receipt is integrable (a point mass), so this `0`
is a genuine expected revenue, not a convention. -/
example : PersonalizedReserve.anonymousReserveBenchmark (Measure.pi μz) = 0 ∧
    Integrable (reserveReceipt (n := 2) 1) (Measure.pi μz) := by
  refine ⟨by rw [PersonalizedReserve.anonymousReserveBenchmark_pi_eq_toReal, product_value_zero,
    ENNReal.toReal_zero], ?_⟩
  rw [pi_μz]
  exact integrable_dirac' (measurable_reserveReceipt zero_le_one)

/-! ### Unbounded reserve revenues: one bidder with geometric values -/

/-- One bidder whose value is `4 ^ k` with probability `2⁻¹ ^ (k + 1)`, `k = 0, 1, 2, …`. -/
noncomputable def geo : Measure ℝ :=
  Measure.sum fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac ((4 : ℝ) ^ k)

instance : IsProbabilityMeasure geo := ⟨by
  rw [geo, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

noncomputable abbrev μg : Fin 1 → Measure ℝ := fun _ => geo

/-- The atom at `4 ^ k` alone puts mass `2⁻¹ ^ (k + 1)` on `[4 ^ k, ∞)`. -/
theorem geo_Ici_ge (k : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ geo (Ici ((4 : ℝ) ^ k)) := by
  rw [geo, Measure.sum_apply _ measurableSet_Ici]
  refine le_trans (le_of_eq ?_) (le_tsum _ k)
  simp [Measure.dirac_apply' _ measurableSet_Ici]

/-- At the reserve `4 ^ k`, the extended revenue is at least `4 ^ k * 2⁻¹ ^ (k + 1) = 2 ^ k / 2`
(layer-cake formula of the provider, first term only). -/
theorem revenue_ge (k : ℕ) :
    ENNReal.ofReal ((4 : ℝ) ^ k) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤
      anonymousReserveRevenue μg ((4 : ℝ) ^ k) := by
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  rw [anonymousReserveRevenue_eq μg h4.le]
  refine le_trans ?_ le_self_add
  gcongr
  rw [MathlibExt.Probability.OrderStatistics.pi_le_highestBid μg h4, Fin.prod_univ_one,
    ← prob_compl_eq_one_sub measurableSet_Iio, compl_Iio]
  exact geo_Ici_ge k

/-- Each reserve revenue is finite: one bidder never pays more than the reserve. -/
theorem revenue_lt_top {r : ℝ} (hr : 0 ≤ r) : anonymousReserveRevenue μg r < ⊤ := by
  have hb : ∀ b : Fin 1 → ℝ, reserveReceipt r b ≤ r := fun b => by
    have h2 : secondHighestBid b = 0 := by
      simp [MathlibExt.Probability.OrderStatistics.secondHighestBid]
    rw [reserveReceipt_eq_ite hr]
    split_ifs
    · rw [h2]; exact max_le le_rfl hr
    · exact hr
  calc anonymousReserveRevenue μg r ≤ ∫⁻ _, ENNReal.ofReal r ∂Measure.pi μg :=
        lintegral_mono fun b => ENNReal.ofReal_le_ofReal (hb b)
    _ < ⊤ := by simp

/-- The same lower bound as a real number: `2 ^ k / 2` at the reserve `4 ^ k`. -/
theorem ofReal_le_revenue (k : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ k / 2) ≤ anonymousReserveRevenue μg ((4 : ℝ) ^ k) := by
  refine le_trans (le_of_eq ?_) (revenue_ge k)
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  calc (2 : ℝ≥0∞) ^ k / 2 = 2 ^ k * (2 ^ k * (2 ^ k)⁻¹) * 2⁻¹ := by
        rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one, div_eq_mul_inv]
    _ = (4 : ℝ≥0∞) ^ k * 2⁻¹ ^ (k + 1) := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_pow, ENNReal.inv_pow, pow_succ]; ring

/-- The reserve revenues are unbounded, so the extended benchmark is `⊤`. -/
theorem benchmark_eq_top : SingleItemPricing.anonymousReserveBenchmark μg = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    (2 * (SingleItemPricing.anonymousReserveBenchmark μg).toReal) (by norm_num : (1 : ℝ) < 2)
  have h := (ofReal_le_revenue k).trans
    (anonymousReserveRevenue_le_benchmark μg (by positivity : (0 : ℝ) ≤ 4 ^ k))
  linarith [(ENNReal.ofReal_le_iff_le_toReal hne).1 h]

/-- Directly, without the bridge: the real revenues are unbounded, so the real-valued supremum
`PersonalizedReserve.anonymousReserveBenchmark` returns `0` by convention. -/
theorem real_benchmark_eq_zero :
    PersonalizedReserve.anonymousReserveBenchmark (Measure.pi μg) = 0 := by
  unfold PersonalizedReserve.anonymousReserveBenchmark
  refine Real.iSup_of_not_bddAbove ?_
  rintro ⟨c, hc⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * c) (by norm_num : (1 : ℝ) < 2)
  have h4 : (0 : ℝ) ≤ 4 ^ k := by positivity
  have hmem := hc ⟨⟨4 ^ k, h4⟩, rfl⟩
  simp only at hmem
  rw [← PersonalizedReserve.integral_reserveReceipt_eq h4,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (reserveReceipt_nonneg h4))
      (measurable_reserveReceipt h4).aestronglyMeasurable] at hmem
  have hr := (ENNReal.ofReal_le_iff_le_toReal (revenue_lt_top h4).ne).1 (ofReal_le_revenue k)
  rw [anonymousReserveRevenue] at hr
  linarith

/-- The bridge gives the same `0`: it is `⊤.toReal`. -/
example : PersonalizedReserve.anonymousReserveBenchmark (Measure.pi μg) = 0 := by
  rw [PersonalizedReserve.anonymousReserveBenchmark_pi_eq_toReal, benchmark_eq_top,
    ENNReal.toReal_top]

/-- False finite control: the extended benchmark of this law is not the finite value `2`. -/
example : SingleItemPricing.anonymousReserveBenchmark μg ≠ ENNReal.ofReal 2 := by
  rw [benchmark_eq_top]; exact ENNReal.top_ne_ofReal

/-- With the same marginals, the product law satisfies the bridge. -/
example : PersonalizedReserve.anonymousReserveBenchmark (Measure.pi fun _ : Fin 2 => μ0) =
    (SingleItemPricing.anonymousReserveBenchmark fun _ : Fin 2 => μ0).toReal :=
  PersonalizedReserve.anonymousReserveBenchmark_pi_eq_toReal _

/-- The finite-benchmark form at the point-mass pair. -/
example : ENNReal.ofReal (PersonalizedReserve.anonymousReserveBenchmark (Measure.pi μpt)) =
    SingleItemPricing.anonymousReserveBenchmark μpt :=
  PersonalizedReserve.ofReal_anonymousReserveBenchmark_pi μpt (by rw [product_value]; simp)

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousReserveBenchmarkBridge
