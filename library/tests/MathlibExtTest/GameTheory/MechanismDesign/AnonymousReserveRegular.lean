/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveRegular
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Checks for the regular-class sharpness of `π²/6` -/

open MeasureTheory Filter Real Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

example : sSup regularRatios = ENNReal.ofReal (π ^ 2 / 6) := sSup_regularRatios

/-- A concrete grid on `[2, 10]`. -/
private noncomputable def grid210 : ReserveGrid := ⟨2, 10, by norm_num, by norm_num⟩

example : (∀ n, anonymousPricingBenchmark (grid210.lawFin n) ≤ 1) ∧
    ENNReal.ofReal (π ^ 2 / 6 - (grid210.a - 1) - 1 / grid210.b) ≤
      liminf (fun n => anonymousReserveBenchmark (grid210.lawFin n)) atTop :=
  ⟨fun n => grid210.anonymousPricingBenchmark_lawFin_le_one n,
    grid210.le_liminf_anonymousReserveBenchmark⟩

-- Every bidder of the grid is regular.
example (n : ℕ) (i : Fin (ReserveGrid.gridIndexBound n + 1)) : IsRegular (grid210.lawFin n i) :=
  grid210.lawFin_isRegular n i

-- The law of the two-bidder member of the i.i.d. witness family is irregular. This concerns
-- that member only; it does not by itself rule out a regular tail of the family.
example : ¬ IsRegular (witnessLaw 1) := not_isRegular_witnessLaw_one

/-! ### Numbers for the grid on `[2, 10]` -/

-- With one cell (`n = 0`) the grid has mesh `8`, points `2` and `10`, and two bidders.
example : grid210.δ 0 = 8 ∧ grid210.pt 0 0 = 2 ∧ grid210.pt 0 1 = 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [ReserveGrid.δ, ReserveGrid.pt, grid210]

example : ReserveGrid.gridIndexBound 0 + 1 = 2 := rfl

-- `V(2) = 2 log 2`, and the top bidder's budget `ρ₁` is `V(10)`.
example : vBudget 2 = 2 * Real.log 2 := by
  unfold vBudget
  rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.log_inv]
  ring

example : grid210.ρ 0 1 = vBudget 10 := by
  simp [ReserveGrid.ρ, ReserveGrid.Vg, ReserveGrid.pt, ReserveGrid.δ, grid210]

example : 0 < anonymousPricingBenchmark (grid210.lawFin 0) :=
  grid210.anonymousPricingBenchmark_lawFin_pos 0

-- Fix the endpoints and refine the mesh. The lower bound on the liminf is at least `0.54`.
example : ENNReal.ofReal (54 / 100) ≤
    liminf (fun n => anonymousReserveBenchmark (grid210.lawFin n)) atTop := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) grid210.le_liminf_anonymousReserveBenchmark
  have h : grid210.a = 2 ∧ grid210.b = 10 := ⟨rfl, rfl⟩
  rw [h.1, h.2]
  nlinarith [Real.pi_gt_d2]

-- The explicit lower bound for these endpoints is below `0.6`. This is not an upper bound
-- on the liminf or on the revenue of any market.
example : π ^ 2 / 6 - (grid210.a - 1) - 1 / grid210.b < 6 / 10 := by
  have h : grid210.a = 2 ∧ grid210.b = 10 := ⟨rfl, rfl⟩
  rw [h.1, h.2]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

-- Two i.i.d. witness bidders do not form a regular market.
example : ¬ ∀ i : Fin 2, IsRegular ((fun _ : Fin 2 => witnessLaw 1) i) :=
  fun h => not_isRegular_witnessLaw_one (h 0)

/-! ### The index `above` at and beyond the endpoints -/

-- At the lower endpoint `x = a = 2` the index `1` is right: `pt 0 1 = 10` is the first point
-- above `2`.
example : grid210.above 0 2 = 1 := by
  simp [ReserveGrid.above, ReserveGrid.δ, grid210]

-- Below `a` it is not: `above 0 1 = 1`, but the first grid point above `1` is `pt 0 0 = 2`.
example : grid210.above 0 1 = 1 ∧ (1 : ℝ) < grid210.pt 0 0 := by
  refine ⟨?_, by norm_num [ReserveGrid.pt, grid210]⟩
  simp only [ReserveGrid.above, ReserveGrid.δ, grid210]
  rw [Nat.floor_eq_zero.2 (by norm_num)]

-- At `x = b = 10` the index is `2`, beyond the last grid index `n + 1 = 1`.
example : grid210.above 0 10 = 2 := by
  simp only [ReserveGrid.above, ReserveGrid.δ, grid210]
  norm_num

/-! ### The tail identity needs `1 < x` -/

-- At `x = 1/2`, `log (1 - 2) = log (-1) = 0`, so `V(1/2) = 0` and the left side of
-- `one_sub_exp_mul_eq` is `0`, while `tailBound (1 / (1/2)) = tailBound 2 = 2`.
example : 1 - Real.exp (-(vBudget (1 / 2) / (1 / 2))) * (1 + vBudget (1 / 2) / (1 / 2)) = 0 ∧
    tailBound (1 / (1 / 2)) = 2 := by
  have hV : vBudget (1 / 2) = 0 := by
    unfold vBudget
    rw [show (1 : ℝ) - (1 / 2)⁻¹ = -1 by norm_num, Real.log_neg_eq_log, Real.log_one]
    ring
  refine ⟨by rw [hV]; simp, ?_⟩
  unfold tailBound
  rw [show (1 : ℝ) - 1 / (1 / 2) = -1 by norm_num, Real.log_neg_eq_log, Real.log_one]
  norm_num

-- With `x = 2 > 1` the identity holds.
example : 1 - Real.exp (-(vBudget 2 / 2)) * (1 + vBudget 2 / 2) = tailBound (1 / 2) :=
  one_sub_exp_mul_eq (by norm_num)

/-! ### A price and its receipt on the grid `[2, 10]` -/

-- A common price `2` collects `2` from the bids `(2, 10)` (a tie accepts), and nothing from
-- bids below it.
example : anonymousReceipt 2 ![(2 : ℝ), 10] = 2 ∧ anonymousReceipt 11 ![(2 : ℝ), 10] = 0 := by
  constructor
  · simp [anonymousReceipt]
  · simp [anonymousReceipt, Fin.exists_fin_two]; norm_num

-- Against the one-cell grid, the price `2` sells with probability at most `1/2`, because
-- `2 · P(sale) ≤ AP ≤ 1`.
example : ENNReal.ofReal 2 * Measure.pi (grid210.lawFin 0) {b | 2 ≤ highestBid b} ≤ 1 :=
  (ofReal_mul_measure_le_highestBid_le_anonymousPricingBenchmark _ (by norm_num)).trans
    (grid210.anonymousPricingBenchmark_lawFin_le_one 0)

/-! ### Each admissibility condition excludes a market -/

-- Positive `AP`: one bidder whose value is `0` is regular, but `AP = 0`, so it is excluded.
example : IsRegular (Measure.dirac (0 : ℝ)) ∧
    anonymousPricingBenchmark (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) = 0 ∧
    ¬ IsAdmissible (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) := by
  have hR : ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve (Measure.dirac (0 : ℝ)) q = 0 := by
    intro q hq
    have hset : {v : ℝ | q ≤ acceptProb (Measure.dirac 0) v} = Iic 0 := by
      ext v
      by_cases hv : v ≤ 0
      · simp [acceptProb, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici, hv, hq.2]
      · have : ¬ (0 : ℝ) ∈ Ici v := by simpa using hv
        simp [acceptProb, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici, hv,
          not_le.2 hq.1]
    simp [revenueCurve, quantilePrice, hset, csSup_Iic]
  have hAP : anonymousPricingBenchmark (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) = 0 := by
    refine le_antisymm (iSup₂_le fun p hp => ?_) zero_le
    rw [ofReal_integral_anonymousReceipt _ hp]
    rcases hp.lt_or_eq with hp | rfl
    · rw [pi_le_highestBid _ hp]
      simp [Measure.dirac_apply' _ measurableSet_Iio, hp]
    · simp
  exact ⟨(concaveOn_const 0 (convex_Ioc 0 1)).congr fun q hq => (hR q hq).symm, hAP,
    fun h => h.2.2.1 hAP⟩

-- Nonnegative values: a bidder whose value is `-1` is excluded.
example : ¬ IsAdmissible (fun _ : Fin 1 => Measure.dirac (-1 : ℝ)) := fun h => by
  have := h.2.1 0
  simp [Measure.dirac_apply' _ measurableSet_Iio] at this

-- Probability laws: the measure `2 • δ₁` is excluded.
example : ¬ IsAdmissible (fun _ : Fin 1 => (2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := fun h => by
  have := (h.1 0).measure_univ
  simp at this

-- Nonempty markets: with no bidder, `AP = 0`; `regularRatios` only uses `Fin (n + 1)`.
example : anonymousPricingBenchmark (fun _ : Fin 0 => Measure.dirac (1 : ℝ)) = 0 := by
  simp [anonymousPricingBenchmark, anonymousReceipt]

/-- A one-bidder law with atoms `4^k` of mass `2^-(k+1)`. At price `4^k` the atom at that
price alone contributes `2^k / 2`; all higher atoms also buy. -/
noncomputable def heavyLaw : Measure ℝ :=
  Measure.sum fun k : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((4 : ℝ) ^ k)

theorem heavyLaw_univ : heavyLaw univ = 1 := by
  rw [heavyLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

instance : IsProbabilityMeasure heavyLaw := ⟨heavyLaw_univ⟩

theorem le_heavyLaw_Ici (k : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ≤ heavyLaw (Ici ((4 : ℝ) ^ k)) := by
  rw [heavyLaw, Measure.sum_apply _ measurableSet_Ici]
  refine le_trans ?_ (le_tsum _ k)
  simp [Measure.dirac_apply' _ measurableSet_Ici]

-- Only the atom at 1 lies below price 4. The sale includes all the atoms from 4 upwards,
-- not only the atom at 4.
private theorem heavyLaw_Iio_four : heavyLaw (Iio (4 : ℝ)) = (2 : ℝ≥0∞)⁻¹ := by
  rw [heavyLaw, Measure.sum_apply _ measurableSet_Iio, tsum_eq_single 0]
  · norm_num [smul_apply, Measure.dirac_apply' _ measurableSet_Iio]
  · intro j hj
    have hge : (4 : ℝ) ≤ 4 ^ j := by
      calc (4 : ℝ) = 4 ^ 1 := by norm_num
           _ ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.mpr hj)
    simp [Measure.dirac_apply' _ measurableSet_Iio, not_lt_of_ge hge]

example : 1 - heavyLaw.real (Iio 4) = 1 / 2 ∧
    (∫ b, anonymousReceipt 4 b ∂Measure.pi (fun _ : Fin 1 => heavyLaw)) = 2 := by
  have h : heavyLaw.real (Iio 4) = 1 / 2 := by
    rw [measureReal_def, heavyLaw_Iio_four]
    norm_num
  rw [expectedAnonymousRevenue_eq]
  norm_num [h]

-- Finite `AP`: this one-bidder market has `AP = ∞` and is excluded.
example : anonymousPricingBenchmark (fun _ : Fin 1 => heavyLaw) = ⊤ ∧
    ¬ IsAdmissible (fun _ : Fin 1 => heavyLaw) := by
  have hk : ∀ k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k) * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ≤
      anonymousPricingBenchmark (fun _ : Fin 1 => heavyLaw) := by
    intro k
    refine le_trans ?_ (ofReal_mul_measure_le_highestBid_le_anonymousPricingBenchmark
      (p := (4 : ℝ) ^ k) _ (by positivity))
    gcongr
    refine (le_heavyLaw_Ici k).trans ?_
    have hsub : Set.pi univ (fun _ : Fin 1 => Ici ((4 : ℝ) ^ k)) ⊆
        {b : Fin 1 → ℝ | (4 : ℝ) ^ k ≤ highestBid b} := by
      intro b hb
      exact (le_highestBid_iff (by positivity)).2 ⟨0, hb 0 (mem_univ _)⟩
    calc heavyLaw (Ici ((4 : ℝ) ^ k))
        = Measure.pi (fun _ : Fin 1 => heavyLaw) (Set.pi univ fun _ => Ici ((4 : ℝ) ^ k)) := by
          rw [Measure.pi_pi]; simp
      _ ≤ _ := measure_mono hsub
  have htop : anonymousPricingBenchmark (fun _ : Fin 1 => heavyLaw) = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (2 * (r : ℝ)) (by norm_num : (1 : ℝ) < 2)
    refine le_trans ?_ (hk k)
    have h4 : ENNReal.ofReal ((4 : ℝ) ^ k) = 2 ^ k * 2 ^ k := by
      rw [ENNReal.ofReal_pow (by norm_num), ← mul_pow, show (4 : ℝ) = 2 * 2 by norm_num,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have h1 : (2 : ℝ≥0∞) ^ k * 2⁻¹ ^ k = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    have h2 : (2 : ℝ≥0∞) ^ k * 2 ^ k * 2⁻¹ ^ (k + 1) = 2 ^ k * 2⁻¹ := by
      rw [pow_succ, show (2 : ℝ≥0∞) ^ k * 2 ^ k * (2⁻¹ ^ k * 2⁻¹) =
        2 ^ k * (2 ^ k * 2⁻¹ ^ k) * 2⁻¹ by ring, h1, mul_one]
    have h3 : (2 : ℝ≥0∞) ^ k * 2⁻¹ = ENNReal.ofReal (2 ^ k / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, div_eq_mul_inv]
    rw [h4, h2, h3, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ two_pos]; linarith)
  exact ⟨htop, fun h => h.2.2.2 htop⟩
