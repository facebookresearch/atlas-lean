/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveRevenue

/-! # Checks for the anonymous reserve upper bound

The receipt on a concrete profile, a bid tied with the reserve, the price `0` with a negative
bid, the layer-cake formula at an atom on the reserve (where the exclusive tail would give `0`),
the posted-price formula, the bound for arbitrary independent laws, and its real-valued form when
anonymous pricing has finite benchmark.
-/

open MeasureTheory Real
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- On bids `(5, 4)` with reserve `2` the winner pays the second bid `4`.
example : secondHighestBid (![5, 4] : Fin 2 → ℝ) = 4 := by
  rw [← max_zero_vickreyPrice, vickreyPrice_finTwo]; norm_num

example : reserveReceipt 2 (![5, 4] : Fin 2 → ℝ) = 4 := by
  rw [reserveReceipt_finTwo]; norm_num

-- The upper bound for any three independent laws.
example (μ : Fin 3 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    anonymousReserveBenchmark μ ≤ ENNReal.ofReal (π ^ 2 / 6) * anonymousPricingBenchmark μ :=
  anonymousReserveBenchmark_le μ

-- With finite anonymous pricing benchmark the Bochner integral is a genuine expectation.
example (μ : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : anonymousPricingBenchmark μ ≠ ⊤) :
    Integrable (reserveReceipt 1) (Measure.pi μ) ∧
      ∫ b, reserveReceipt 1 b ∂Measure.pi μ ≤ π ^ 2 / 6 * (anonymousPricingBenchmark μ).toReal :=
  ⟨integrable_reserveReceipt μ h zero_le_one, integral_reserveReceipt_le μ h zero_le_one⟩

-- The two preparatory bounds under the normalization `AP ≤ 1`.
example (μ : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : anonymousPricingBenchmark μ ≤ 1) :
    (1 - 1 / 3 : ℝ) ≤ ∏ i, (μ i (Set.Iio 3)).toReal ∧
      Measure.pi μ {b | 3 < secondHighestBid b} ≤ ENNReal.ofReal (tailBound (1 / 3)) :=
  ⟨one_sub_div_le_prod_of_benchmark_le μ zero_le_one (by simpa using h) (by norm_num),
    pi_lt_secondHighestBid_le_of_benchmark_le μ one_pos (by simpa using h) (by norm_num)⟩

-- A bid tied with the reserve sells, at the reserve: bids `(2, 1)` with reserve `2` pay `2`, as
-- `reserveReceipt_eq_ite` predicts with `highestBid = 2` and `secondHighestBid = 1`.
example : reserveReceipt 2 (![2, 1] : Fin 2 → ℝ) = 2 := by
  rw [reserveReceipt_finTwo]; norm_num

example : secondHighestBid (![2, 1] : Fin 2 → ℝ) = 1 := by
  rw [← max_zero_vickreyPrice, vickreyPrice_finTwo]; norm_num

-- Price `0` with a negative bid: nothing is paid, although `0 ≤ highestBid` holds by the clamp.
example : anonymousReceipt 0 (![-1] : Fin 1 → ℝ) = 0 ∧ (0 : ℝ) ≤ highestBid (![-1] : Fin 1 → ℝ) :=
  ⟨by simp [anonymousReceipt], highestBid_nonneg _⟩

-- The layer-cake formula with an atom on the reserve: one bidder of value `1`, reserve `1`, earns
-- `1`.
example : anonymousReserveRevenue (fun _ : Fin 1 => Measure.dirac (1 : ℝ)) 1 = 1 := by
  have h2 : ∀ t ∈ Set.Ioi (1 : ℝ),
      Measure.pi (fun _ : Fin 1 => Measure.dirac (1 : ℝ)) {b | t < secondHighestBid b} = 0 :=
    fun t ht => by
      rw [pi_lt_secondHighestBid_eq _ (le_of_lt (lt_trans one_pos ht))]
      simp
  rw [anonymousReserveRevenue_eq _ zero_le_one, setLIntegral_congr_fun measurableSet_Ioi h2,
    lintegral_zero, add_zero, pi_le_highestBid _ one_pos]
  simp [Measure.dirac_apply' _ measurableSet_Iio]

-- Control for the inclusive tail: the same bidder never bids strictly above `1`, so the
-- exclusive form `r P(highestBid > r)` would give `0`.
example : Measure.pi (fun _ : Fin 1 => Measure.dirac (1 : ℝ)) {b | 1 < highestBid b} = 0 := by
  have hsub : {b : Fin 1 → ℝ | 1 < highestBid b} ⊆ Set.univ.pi fun _ => Set.Ioi 1 := by
    intro b hb i _
    obtain ⟨j, hj⟩ := (lt_highestBid_iff zero_le_one).1 hb
    rw [Subsingleton.elim i j]
    exact hj
  refine measure_mono_null hsub ?_
  rw [Measure.pi_pi]
  simp [Measure.dirac_apply' _ measurableSet_Ioi]

-- The posted-price formula at an atom on the price: the expected receipt of price `1` is `1`.
example : ENNReal.ofReal
    (∫ v, anonymousReceipt 1 v ∂Measure.pi (fun _ : Fin 1 => Measure.dirac (1 : ℝ))) = 1 := by
  rw [ofReal_integral_anonymousReceipt _ zero_le_one, pi_le_highestBid _ one_pos]
  simp [Measure.dirac_apply' _ measurableSet_Iio]
