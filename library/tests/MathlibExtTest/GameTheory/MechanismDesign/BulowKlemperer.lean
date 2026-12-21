/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
open MathlibExt.GameTheory.MechanismDesign.SingleParameter (virtualValue postedPricePayment)
open MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism (vickrey)

namespace MathlibExtTest.GameTheory.MechanismDesign.BulowKlemperer

/-! ### Uniform values on `[0, 1]` -/

theorem uniform_integral_eq_one : ∫ t in (0 : ℝ)..1, (fun _ => (1 : ℝ)) t = 1 := by
  simp

theorem uniform_virtualValue (t : ℝ) :
    virtualValue (fun _ => (1 : ℝ)) 0 1 uniform_integral_eq_one t = 2 * t - 1 := by
  unfold virtualValue
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, div_one]
  ring

theorem uniform_regular :
    MonotoneOn (virtualValue (fun _ => (1 : ℝ)) 0 1 uniform_integral_eq_one) (Icc 0 1) := by
  intro s _ t _ hst
  rw [uniform_virtualValue, uniform_virtualValue]
  linarith

theorem uniform_continuousOn : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) :=
  continuousOn_const

theorem uniform_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (fun _ : ℝ => (1 : ℝ)) t := fun _ _ => one_pos

/-! ### Basic exercise: fallback revenue equality, before any optimality -/

/-- The fallback auction built from the two-bidder Vickrey auction earns, with three uniform
bidders, exactly what the two-bidder Vickrey auction earns. -/
example :
    ∫ t, ∑ j, fallbackPay (vickrey 2).pay t j ∂(profileLaw 3 (fun _ => (1 : ℝ)) 1) =
      ∫ t, ∑ i, (vickrey 2).pay t i ∂(profileLaw 2 (fun _ => (1 : ℝ)) 1) := by
  have := isProbabilityMeasure_commonLaw one_pos uniform_continuousOn uniform_pos
    uniform_integral_eq_one
  exact integral_sum_fallbackPay _
    (isAdmissible_vickrey (m := 2) _ le_rfl ae_commonLaw_mem_Icc).integrable_pay

/-- The fallback auction always sells, and its extra bidder pays nothing. -/
example (p : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : (Fin 2 → ℝ) → Fin 2 → ℝ) (t : Fin 3 → ℝ) :
    ∑ j, fallbackAlloc p t j = 1 ∧ fallbackPay x t (Fin.last 2) = 0 :=
  ⟨sum_fallbackAlloc p t, fallbackPay_last x t⟩

/-! ### Synthesis exercise: competition versus optimization for uniform values -/

/-- Every admissible two-bidder mechanism for uniform values earns at most what three uniform
bidders pay in a no-reserve Vickrey auction. -/
example {p x : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hM : IsAdmissible (commonLaw (fun _ => (1 : ℝ)) 1) 0 1 2 p x) :
    ∫ t, ∑ i, x t i ∂(profileLaw 2 (fun _ => (1 : ℝ)) 1) ≤
      ∫ t, vickreyPrice t ∂(profileLaw 3 (fun _ => (1 : ℝ)) 1) :=
  integral_sum_pay_le_integral_vickreyPrice one_pos uniform_continuousOn uniform_pos
    uniform_integral_eq_one uniform_regular hM

/-- The same against the optimal revenue over the whole admissible class. -/
example (n : ℕ) :
    optimalRevenue n (fun _ => (1 : ℝ)) 1 ≤
      ∫ t, vickreyPrice t ∂(profileLaw (n + 1) (fun _ => (1 : ℝ)) 1) :=
  optimalRevenue_le_integral_vickreyPrice one_pos uniform_continuousOn uniform_pos
    uniform_integral_eq_one uniform_regular n

/-- The Vickrey auction itself is a benchmark mechanism, so the Vickrey revenue does not
decrease when a bidder is added. -/
example :
    ∫ t, ∑ i, (vickrey 2).pay t i ∂(profileLaw 2 (fun _ => (1 : ℝ)) 1) ≤
      ∫ t, vickreyPrice t ∂(profileLaw 3 (fun _ => (1 : ℝ)) 1) := by
  have := isProbabilityMeasure_commonLaw one_pos uniform_continuousOn uniform_pos
    uniform_integral_eq_one
  exact integral_sum_pay_le_integral_vickreyPrice one_pos uniform_continuousOn uniform_pos
    uniform_integral_eq_one uniform_regular
    (isAdmissible_vickrey (m := 2) _ le_rfl ae_commonLaw_mem_Icc)

/-! ### Boundary cases -/

/-- With `n = 0` incumbents the theorem compares `0` with the Vickrey revenue of a single
bidder, who pays nothing: both sides are `0`. -/
example :
    ∫ t, ∑ i : Fin 0, (fun (_ : Fin 0 → ℝ) (_ : Fin 0) => (0 : ℝ)) t i
        ∂(profileLaw 0 (fun _ => (1 : ℝ)) 1) ≤
      ∫ t, vickreyPrice t ∂(profileLaw 1 (fun _ => (1 : ℝ)) 1) :=
  integral_sum_pay_le_integral_vickreyPrice one_pos uniform_continuousOn uniform_pos
    uniform_integral_eq_one uniform_regular (isAdmissible_zero _ 0 1 0)

example : ∫ t, vickreyPrice t ∂(profileLaw 1 (fun _ => (1 : ℝ)) 1) = 0 := by
  simp [vickreyPrice_fin_one]

/-! ### The highest other bid -/

/-- `otherMax` excludes the given bidder, who need not be the winner: excluding the middle
bidder from the bids `(4, 1, 3)` leaves the highest bid `4`. -/
example : otherMax (1 : Fin 3) (![4, 1, 3] : Fin 3 → ℝ) = 4 := by
  unfold otherMax
  have hmem : (0 : Fin 3) ∈ Finset.univ.erase (1 : Fin 3) := by decide
  rw [dite_eq_left ⟨0, hmem⟩]
  refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_) ?_
  · fin_cases j <;> norm_num
  · simpa using Finset.le_sup' (f := (![4, 1, 3] : Fin 3 → ℝ)) hmem

/-- Excluding the winner from the same bids leaves `3`, not the overall maximum `4`. -/
example : otherMax (0 : Fin 3) (![4, 1, 3] : Fin 3 → ℝ) = 3 := by
  unfold otherMax
  have hmem : (2 : Fin 3) ∈ Finset.univ.erase (0 : Fin 3) := by decide
  rw [dite_eq_left ⟨2, hmem⟩]
  refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_) ?_
  · fin_cases j <;> simp_all
  · simpa using Finset.le_sup' (f := (![4, 1, 3] : Fin 3 → ℝ)) hmem

/-- With a single bidder there are no other bids, and `otherMax` takes the default `0`. -/
example (c : Fin 1 → ℝ) : otherMax 0 c = 0 := by
  unfold otherMax
  refine dite_eq_right fun hne => ?_
  exfalso
  obtain ⟨k, hk⟩ := hne
  exact (Finset.mem_erase.mp hk).1 (Subsingleton.elim _ _)

theorem vickreyWinner_example (c : ℝ) (hc : c ≤ 4 / 5) :
    vickreyWinner (![4 / 5, 1 / 10, c] : Fin 3 → ℝ) = 0 := by
  rw [vickreyWinner_eq_iff]
  refine ⟨fun j => ?_, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  fin_cases j <;> norm_num [hc]

/-- On the draws `(4/5, 1/10, c)` with `1/10 ≤ c ≤ 4/5` the Vickrey auction collects `c`. -/
theorem vickreyPrice_example (c : ℝ) (hc0 : 1 / 10 ≤ c) (hc : c ≤ 4 / 5) :
    vickreyPrice (![4 / 5, 1 / 10, c] : Fin 3 → ℝ) = c := by
  have hw := vickreyWinner_example c hc
  have := vickreyPrice_eq_of_forall_le (b := (![4 / 5, 1 / 10, c] : Fin 3 → ℝ)) (k := 2)
    (by rw [hw]; decide) (fun j hj => by
      rw [hw] at hj
      fin_cases j
      · exact absurd rfl hj
      · simpa using hc0
      · exact le_rfl)
  simpa using this

/-- Ties at the top go to the least index, who pays the tied bid. -/
example : vickreyWinner (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) = 0 ∧
    vickreyPrice (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) = 1 / 2 := by
  have hw : vickreyWinner (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) = 0 := by
    rw [vickreyWinner_eq_iff]
    refine ⟨fun j => ?_, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
    fin_cases j <;> norm_num
  refine ⟨hw, ?_⟩
  have := vickreyPrice_eq_of_forall_le (b := (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ)) (k := 1)
    (by rw [hw]; decide) (fun j hj => by
      rw [hw] at hj
      fin_cases j
      · exact absurd rfl hj
      · exact le_rfl
      · norm_num)
  simpa using this

/-- No pointwise version: with one incumbent, the posted price `1/2` collects `1/2` at the
value `4/5`, while the Vickrey auction on `(4/5, 1/10)` collects only `1/10`. -/
example : ¬ ∀ t : Fin 2 → ℝ,
    ∑ i, postedPricePayment (1 / 2) (Fin.init t i) ≤ vickreyPrice t := by
  intro hall
  have hw : vickreyWinner (![4 / 5, 1 / 10] : Fin 2 → ℝ) = 0 := by
    rw [vickreyWinner_eq_iff]
    refine ⟨fun j => ?_, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
    fin_cases j <;> norm_num
  have hp : vickreyPrice (![4 / 5, 1 / 10] : Fin 2 → ℝ) = 1 / 10 := by
    have := vickreyPrice_eq_of_forall_le (b := (![4 / 5, 1 / 10] : Fin 2 → ℝ)) (k := 1)
      (by rw [hw]; decide) (fun j hj => by
        rw [hw] at hj
        fin_cases j
        · exact absurd rfl hj
        · exact le_rfl)
    simpa using this
  have := hall ![4 / 5, 1 / 10]
  rw [hp] at this
  simp [postedPricePayment, Fin.init] at this
  norm_num at this

end MathlibExtTest.GameTheory.MechanismDesign.BulowKlemperer
