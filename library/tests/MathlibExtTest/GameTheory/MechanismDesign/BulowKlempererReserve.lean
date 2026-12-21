/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BulowKlempererReserve
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
open MathlibExt.GameTheory.MechanismDesign.SingleParameter (virtualValue)
open MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction (reservePay reserveAlloc
  reservePrice reservePay_eq_reservePrice_mul reserveAlloc_update_of_lt
  reserveAlloc_update_of_gt)

namespace MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererReserve

/-! ### Uniform values on `[0, 1]` -/

private theorem uniform_integral_eq_one : ∫ t in (0 : ℝ)..1, (fun _ => (1 : ℝ)) t = 1 := by
  simp

private theorem uniform_virtualValue (t : ℝ) :
    virtualValue (fun _ => (1 : ℝ)) 0 1 uniform_integral_eq_one t = 2 * t - 1 := by
  unfold virtualValue
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, div_one]
  ring

private theorem uniform_regular :
    MonotoneOn (virtualValue (fun _ => (1 : ℝ)) 0 1 uniform_integral_eq_one) (Icc 0 1) := by
  intro s _ t _ hst
  rw [uniform_virtualValue, uniform_virtualValue]
  linarith

private theorem uniform_continuousOn : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) :=
  continuousOn_const

private theorem uniform_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (fun _ : ℝ => (1 : ℝ)) t :=
  fun _ _ => one_pos

/-! ### Synthesis: the monopoly reserve `1/2` versus one more bidder -/

/-- Two uniform bidders facing the monopoly reserve `1/2`, where the virtual value `2t - 1`
vanishes, earn at most what three uniform bidders pay in a no-reserve Vickrey auction. -/
example :
    ∫ t, ∑ i, reservePay (1 / 2) t i ∂(profileLaw 2 (fun _ => (1 : ℝ)) 1) ≤
      ∫ t, vickreyPrice t ∂(profileLaw 3 (fun _ => (1 : ℝ)) 1) := by
  refine integral_sum_reservePay_le_integral_vickreyPrice one_pos uniform_continuousOn
    uniform_pos uniform_integral_eq_one uniform_regular (fun t _ ht => ?_) (fun t _ ht => ?_)
  · rw [uniform_virtualValue]; linarith
  · rw [uniform_virtualValue]; linarith

/-- The reserve that `exists_reserve_optimal_le_integral_vickreyPrice` provides for uniform values
is the monopoly reserve `1/2`; its expected revenue is the optimal revenue and is at most the
Vickrey revenue with one more bidder. -/
example (n : ℕ) : ∃ r ∈ Ioo (0 : ℝ) 1, r = 1 / 2 ∧
    ∫ t, ∑ i, reservePay r t i ∂(profileLaw n (fun _ => (1 : ℝ)) 1) =
      optimalRevenue n (fun _ => (1 : ℝ)) 1 ∧
    ∫ t, ∑ i, reservePay r t i ∂(profileLaw n (fun _ => (1 : ℝ)) 1) ≤
      ∫ t, vickreyPrice t ∂(profileLaw (n + 1) (fun _ => (1 : ℝ)) 1) := by
  obtain ⟨r, hr, h0, heq, hle⟩ := exists_reserve_optimal_le_integral_vickreyPrice (n := n)
    one_pos uniform_continuousOn uniform_pos uniform_integral_eq_one uniform_regular
  refine ⟨r, hr, ?_, heq, hle⟩
  rw [uniform_virtualValue] at h0
  linarith

/-! ### Boundary: the comparison is not pointwise

On the draws `(4/5, 1/10)` the auction with reserve `1/2` collects `1/2`, while the Vickrey
auction on `(4/5, 1/10, 1/5)` collects `1/5`. -/

private theorem reservePrice_example_zero :
    reservePrice (1 / 2) (![4 / 5, 1 / 10] : Fin 2 → ℝ) 0 = 1 / 2 := by
  unfold reservePrice
  rw [show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.fold_singleton]
  norm_num

private theorem reservePrice_example_one :
    reservePrice (1 / 2) (![4 / 5, 1 / 10] : Fin 2 → ℝ) 1 = 4 / 5 := by
  unfold reservePrice
  rw [show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.fold_singleton]
  norm_num

private theorem reserve_example :
    ∑ i, reservePay (1 / 2) (![4 / 5, 1 / 10] : Fin 2 → ℝ) i = 1 / 2 := by
  set t : Fin 2 → ℝ := ![4 / 5, 1 / 10] with ht
  have h0 : reserveAlloc (1 / 2) t 0 = 1 := by
    have := reserveAlloc_update_of_lt (r := 1 / 2) (t := t) (i := 0) (z := t 0)
      (by rw [reservePrice_example_zero]; norm_num [ht])
    rwa [Function.update_eq_self] at this
  have h1 : reserveAlloc (1 / 2) t 1 = 0 := by
    have := reserveAlloc_update_of_gt (r := 1 / 2) (t := t) (i := 1) (z := t 1)
      (by rw [reservePrice_example_one]; norm_num [ht])
    rwa [Function.update_eq_self] at this
  rw [Fin.sum_univ_two, reservePay_eq_reservePrice_mul (by norm_num) t 0 (by norm_num [ht]),
    reservePay_eq_reservePrice_mul (by norm_num) t 1 (by norm_num [ht]), h0, h1,
    reservePrice_example_zero]
  norm_num

private theorem vickrey_example : vickreyPrice (![4 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ) = 1 / 5 := by
  have hw : vickreyWinner (![4 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ) = 0 := by
    rw [vickreyWinner_eq_iff]
    refine ⟨fun j => ?_, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
    fin_cases j <;> norm_num
  have := vickreyPrice_eq_of_forall_le (b := (![4 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ)) (k := 2)
    (by rw [hw]; decide) (fun j hj => by
      rw [hw] at hj
      fin_cases j
      · exact absurd rfl hj
      · norm_num
      · exact le_rfl)
  simpa using this

/-- No pointwise version: the reserve auction on the first two draws can beat the Vickrey
auction on all three. -/
example : ¬ ∀ t : Fin 3 → ℝ, ∑ i, reservePay (1 / 2) (Fin.init t) i ≤ vickreyPrice t := by
  intro hall
  have hinit : Fin.init (![4 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ) = ![4 / 5, 1 / 10] := by
    funext j
    fin_cases j <;> rfl
  have := hall ![4 / 5, 1 / 10, 1 / 5]
  rw [hinit, reserve_example, vickrey_example] at this
  norm_num at this

end MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererReserve
