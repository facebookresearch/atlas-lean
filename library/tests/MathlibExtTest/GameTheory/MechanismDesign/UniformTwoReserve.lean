/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.NormNum

open MeasureTheory Set MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! Tests for the second-price auction with a reserve and two uniform bidders. -/

/-! ### Realized receipts -/

/-- Only the higher value clears the reserve: the winner pays the reserve. -/
example : reserveReceipt (1 / 2 : ℝ) ![3 / 10, 4 / 5] = 1 / 2 := by
  rw [reserveReceipt_finTwo]
  norm_num

/-- Both values clear the reserve: the winner pays the smaller value. -/
example : reserveReceipt (1 / 2 : ℝ) ![3 / 5, 4 / 5] = 3 / 5 := by
  rw [reserveReceipt_finTwo]
  norm_num

/-- No value clears the reserve: no sale. -/
example : reserveReceipt (1 / 2 : ℝ) ![1 / 5, 2 / 5] = 0 := by
  rw [reserveReceipt_finTwo]
  norm_num

/-- A bid equal to the reserve buys. -/
example : reserveReceipt (1 / 2 : ℝ) ![1 / 2, 1 / 2] = 1 / 2 := by
  rw [reserveReceipt_finTwo]
  norm_num

/-- Profile `(5, 4)`: the reserve `2` is not binding, `9 / 2` is, and `6` blocks the sale. -/
example : reserveReceipt (2 : ℝ) ![5, 4] = 4 ∧ reserveReceipt (9 / 2 : ℝ) ![5, 4] = 9 / 2 ∧
    reserveReceipt (6 : ℝ) ![5, 4] = 0 := by
  simp only [reserveReceipt_finTwo]
  norm_num

/-- Recipients, not just totals: at `(5, 4)` with reserve `2`, bidder `0` gets the item and pays
`4`; bidder `1` gets nothing and pays nothing. -/
example : reserveAllocation (2 : ℝ) ![5, 4] = ![1, 0] ∧
    reservePayment (2 : ℝ) ![5, 4] = ![4, 0] := by
  have hw : vickreyWinner (![5, 4] : Fin 2 → ℝ) = 0 := by
    rw [vickreyWinner_finTwo]
    norm_num
  have hp : vickreyPrice (![5, 4] : Fin 2 → ℝ) = 4 := by
    rw [vickreyPrice_finTwo]
    norm_num
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [reserveAllocation, reservePayment, hw, hp]

/-- At `(4, 5)` the item goes to bidder `1`. -/
example : reservePayment (2 : ℝ) ![4, 5] = ![0, 4] := by
  have hw : vickreyWinner (![4, 5] : Fin 2 → ℝ) = 1 := by
    rw [vickreyWinner_finTwo]
    norm_num
  have hp : vickreyPrice (![4, 5] : Fin 2 → ℝ) = 4 := by
    rw [vickreyPrice_finTwo]
    norm_num
  ext i
  fin_cases i <;> norm_num [reservePayment, hw, hp]

/-- A tie at the reserve: bidder `0`, the least index, buys at `1`, and bidder `1` pays `0`. -/
example : reservePayment (1 : ℝ) ![1, 1] = ![1, 0] := by
  have hw : vickreyWinner (![1, 1] : Fin 2 → ℝ) = 0 := by
    rw [vickreyWinner_finTwo]
    norm_num
  have hp : vickreyPrice (![1, 1] : Fin 2 → ℝ) = 1 := by
    rw [vickreyPrice_finTwo]
    norm_num
  ext i
  fin_cases i <;> norm_num [reservePayment, hw, hp]

/-- The item is sold exactly when the higher value clears the reserve. -/
example : ∑ i, reserveAllocation (6 : ℝ) ![5, 4] i = 0 ∧
    ∑ i, reserveAllocation (2 : ℝ) ![5, 4] i = 1 := by
  simp only [sum_reserveAllocation, vickreyWinner_bid_finTwo]
  norm_num

/-- With three bidders and nonnegative bids a nonpositive reserve gives the Vickrey price. -/
example (b : Fin 3 → ℝ) (hb : ∀ i, 0 ≤ b i) : reserveReceipt (-1) b = vickreyPrice b :=
  reserveReceipt_of_nonpos (by norm_num) hb

/-! ### The revenue curve -/

/-- The headline is stated for the integral of the receipt, not a polynomial definition. -/
example : uniformTwoReserveRevenue (1 / 4) =
    ∫ b, reserveReceipt (1 / 4) b ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) :=
  rfl

example : uniformTwoReserveRevenue (1 / 4) = 3 / 8 := by
  rw [uniformTwoReserveRevenue, uniformTwo_reserveRevenue (by norm_num) (by norm_num)]
  norm_num

/-- Outside `[0, 1]` the polynomial is not the revenue: at `-1` it is `8 / 3`, at `2` it is
`-19 / 3`. -/
example : uniformTwoReserveRevenue (-1) ≠ (1 + 3 * (-1) ^ 2 - 4 * (-1) ^ 3) / 3 := by
  rw [uniformTwoReserveRevenue_of_nonpos (by norm_num)]
  norm_num

example : uniformTwoReserveRevenue 2 ≠ (1 + 3 * 2 ^ 2 - 4 * 2 ^ 3) / 3 := by
  rw [uniformTwoReserveRevenue_of_one_le (by norm_num)]
  norm_num

/-- The optimal reserve beats no reserve, strictly. -/
example : uniformTwoReserveRevenue 0 < uniformTwoReserveRevenue (1 / 2) := by
  rw [uniformTwoReserveRevenue_zero, uniformTwoReserveRevenue_half]
  norm_num

/-- `1 / 2` is a maximizer over all real reserves. -/
example (r : ℝ) : uniformTwoReserveRevenue r ≤ uniformTwoReserveRevenue (1 / 2) :=
  uniformTwoReserveRevenue_half ▸ uniformTwoReserveRevenue_le r

/-- The optimal anonymous price `1 / √3`, used as a reserve, is strictly suboptimal. -/
example : uniformTwoReserveRevenue (1 / Real.sqrt 3) < 5 / 12 := by
  refine lt_of_le_of_ne (uniformTwoReserveRevenue_le _) fun h => ?_
  have h2 := (uniformTwoReserveRevenue_eq_max_iff _).mp h
  have h3 : Real.sqrt 3 = 2 := by
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    field_simp at h2
    linarith
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [h3] at this
  norm_num at this

/-- The no-reserve revenue is the expected Vickrey price. -/
example : uniformTwoReserveRevenue 0 =
    ∫ b, vickreyPrice b ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [uniformTwoReserveRevenue_zero, integral_vickreyPrice_uniformTwo]

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_reserveRevenue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformTwo_reserveRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwoReserveRevenue_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformTwoReserveRevenue_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwoReserveRevenue_eq_max_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformTwoReserveRevenue_eq_max_iff

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_vickreyPrice_uniformTwo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_vickreyPrice_uniformTwo
