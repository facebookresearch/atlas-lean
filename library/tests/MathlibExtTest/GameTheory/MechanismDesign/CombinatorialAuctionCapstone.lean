/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionVCG
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionDemand
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionCapstone

open Finset
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

/-! ### Capstone: two goods, two single-item bidders and a pair bidder

Items `a = 0` and `b = 1`; bidder `0` values any bundle containing `a` at `5`, bidder `1` any
bundle containing `b` at `5`, and bidder `2` any bundle containing both at `8`. Every bidder
values the empty bundle at `0`. -/

/-- The capstone valuations. -/
noncomputable def value (i : Fin 3) (S : Finset (Fin 2)) : ℝ :=
  if i = 0 then (if (0 : Fin 2) ∈ S then 5 else 0)
  else if i = 1 then (if (1 : Fin 2) ∈ S then 5 else 0)
  else if (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S then 8 else 0

/-- Every bundle of the two goods. -/
private theorem bundles (S : Finset (Fin 2)) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  revert S
  decide

/-- The welfare-maximizing allocation `(a, b, ∅)`. -/
def optimum : Allocation (Fin 3) (Fin 2) :=
  ⟨![{0}, {1}, ∅], by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]⟩

/-- The allocation `(∅, ∅, ab)` that gives the pair bidder both goods. -/
def pairAllocation : Allocation (Fin 3) (Fin 2) :=
  ⟨![∅, ∅, {0, 1}], by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]⟩

private theorem val_zero (S : Finset (Fin 2)) : value 0 S = if (0 : Fin 2) ∈ S then 5 else 0 := rfl

private theorem val_one (S : Finset (Fin 2)) : value 1 S = if (1 : Fin 2) ∈ S then 5 else 0 := rfl

private theorem val_two (S : Finset (Fin 2)) :
    value 2 S = if (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S then 8 else 0 := rfl

/-- If the pair bidder holds both goods, the single-item bidders get nothing they value. -/
private theorem pair_excludes (A : Allocation (Fin 3) (Fin 2))
    (h : (0 : Fin 2) ∈ A.bundle 2 ∧ (1 : Fin 2) ∈ A.bundle 2) :
    value 0 (A.bundle 0) = 0 ∧ value 1 (A.bundle 1) = 0 ∧ value 2 (A.bundle 2) = 8 := by
  have h0 : (0 : Fin 2) ∉ A.bundle 0 := Finset.disjoint_left.1 (A.disjoint_bundle (by decide)) h.1
  have h1 : (1 : Fin 2) ∉ A.bundle 1 := Finset.disjoint_left.1 (A.disjoint_bundle (by decide)) h.2
  simp [val_zero, val_one, val_two, h0, h1, h]

/-- Each single-item bidder's value is at most `5`, and all three values are nonnegative. -/
private theorem val_bounds (A : Allocation (Fin 3) (Fin 2)) :
    value 0 (A.bundle 0) ≤ 5 ∧ value 1 (A.bundle 1) ≤ 5 ∧ 0 ≤ value 0 (A.bundle 0) ∧
      0 ≤ value 1 (A.bundle 1) ∧ 0 ≤ value 2 (A.bundle 2) := by
  simp only [val_zero, val_one, val_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num

/-- Without the pair holding both goods, its value is zero. -/
private theorem pair_absent (A : Allocation (Fin 3) (Fin 2))
    (h : ¬ ((0 : Fin 2) ∈ A.bundle 2 ∧ (1 : Fin 2) ∈ A.bundle 2)) : value 2 (A.bundle 2) = 0 := by
  simp [val_two, h]

/-- **Global optimum.** Every feasible allocation has welfare at most `10`. -/
theorem welfare_le_ten (A : Allocation (Fin 3) (Fin 2)) : ∑ i, value i (A.bundle i) ≤ 10 := by
  rw [Fin.sum_univ_three]
  obtain ⟨b0, b1, -, -, -⟩ := val_bounds A
  by_cases h : (0 : Fin 2) ∈ A.bundle 2 ∧ (1 : Fin 2) ∈ A.bundle 2
  · obtain ⟨e0, e1, e2⟩ := pair_excludes A h
    rw [e0, e1, e2]
    norm_num
  · rw [pair_absent A h]
    linarith

theorem welfare_opt : ∑ i, value i (optimum.bundle i) = 10 := by
  rw [Fin.sum_univ_three]
  simp [optimum, val_zero, val_one, val_two]
  norm_num

/-- **The optimum is unique.** -/
theorem eq_opt_of_welfare (A : Allocation (Fin 3) (Fin 2))
    (h : ∑ i, value i (optimum.bundle i) ≤ ∑ i, value i (A.bundle i)) : A = optimum := by
  rw [welfare_opt, Fin.sum_univ_three] at h
  obtain ⟨b0, b1, -, -, -⟩ := val_bounds A
  have hp : ¬ ((0 : Fin 2) ∈ A.bundle 2 ∧ (1 : Fin 2) ∈ A.bundle 2) := by
    intro hp
    obtain ⟨e0, e1, e2⟩ := pair_excludes A hp
    rw [e0, e1, e2] at h
    norm_num at h
  rw [pair_absent A hp] at h
  have ha : (0 : Fin 2) ∈ A.bundle 0 := by
    by_contra ha
    simp only [val_zero, ha, ↓reduceIte] at h
    linarith
  have hb : (1 : Fin 2) ∈ A.bundle 1 := by
    by_contra hb
    simp only [val_one, hb, ↓reduceIte] at h
    linarith
  have ha1 : (1 : Fin 2) ∉ A.bundle 0 := Finset.disjoint_left.1 (A.disjoint_bundle (by decide)) hb
  have hb0 : (0 : Fin 2) ∉ A.bundle 1 := Finset.disjoint_left.1 (A.disjoint_bundle (by decide)) ha
  have hc0 : (0 : Fin 2) ∉ A.bundle 2 := Finset.disjoint_left.1 (A.disjoint_bundle (by decide)) ha
  have hc1 : (1 : Fin 2) ∉ A.bundle 2 := Finset.disjoint_left.1 (A.disjoint_bundle (by decide)) hb
  ext i x
  fin_cases i <;> fin_cases x <;> simp_all [optimum]

/-- **Winner determination chooses `(a, b, ∅)`.** -/
theorem allocate_val : allocate value = optimum :=
  allocate_eq_of_unique eq_opt_of_welfare

/-- **The optimal welfare is `10`.** -/
theorem maxWelfare_val : maxWelfare value = 10 := by
  rw [← welfare_allocate, allocate_val, welfare_opt]

private theorem others_eq (i : Fin 3) (A : Allocation (Fin 3) (Fin 2)) :
    VCG.othersWelfare (outcomeValuation value) i A =
      ∑ j, value j (A.bundle j) - value i (A.bundle i) := by
  have := VCG.welfare_eq (outcomeValuation value) i A
  rw [welfare_outcomeValuation] at this
  simp only [outcomeValuation] at this
  linarith

/-- **Pivot of bidder `a`: the others can get `8`.** -/
theorem clarkePivot_zero : VCG.clarkePivot 0 (outcomeValuation value) = 8 := by
  apply le_antisymm
  · refine sup'_le _ _ fun A _ => ?_
    rw [others_eq, Fin.sum_univ_three]
    obtain ⟨-, b1, -, -, -⟩ := val_bounds A
    by_cases h : (0 : Fin 2) ∈ A.bundle 2 ∧ (1 : Fin 2) ∈ A.bundle 2
    · obtain ⟨e0, e1, e2⟩ := pair_excludes A h
      rw [e0, e1, e2]
      norm_num
    · rw [pair_absent A h]
      linarith
  · refine le_trans (le_of_eq ?_)
      (le_sup' (fun B => VCG.othersWelfare (outcomeValuation value) 0 B) (mem_univ pairAllocation))
    rw [others_eq, Fin.sum_univ_three]
    simp [pairAllocation, val_zero, val_one, val_two]

/-- **Pivot of bidder `b`: the others can get `8`.** -/
theorem clarkePivot_one : VCG.clarkePivot 1 (outcomeValuation value) = 8 := by
  apply le_antisymm
  · refine sup'_le _ _ fun A _ => ?_
    rw [others_eq, Fin.sum_univ_three]
    obtain ⟨b0, -, -, -, -⟩ := val_bounds A
    by_cases h : (0 : Fin 2) ∈ A.bundle 2 ∧ (1 : Fin 2) ∈ A.bundle 2
    · obtain ⟨e0, e1, e2⟩ := pair_excludes A h
      rw [e0, e1, e2]
      norm_num
    · rw [pair_absent A h]
      linarith
  · refine le_trans (le_of_eq ?_)
      (le_sup' (fun B => VCG.othersWelfare (outcomeValuation value) 1 B) (mem_univ pairAllocation))
    rw [others_eq, Fin.sum_univ_three]
    simp [pairAllocation, val_zero, val_one, val_two]

/-- **Pivot of the pair bidder: the others can get `10`.** -/
theorem clarkePivot_two : VCG.clarkePivot 2 (outcomeValuation value) = 10 := by
  apply le_antisymm
  · refine sup'_le _ _ fun A _ => ?_
    rw [others_eq, Fin.sum_univ_three]
    obtain ⟨b0, b1, -, -, -⟩ := val_bounds A
    linarith
  · refine le_trans (le_of_eq ?_)
      (le_sup' (fun B => VCG.othersWelfare (outcomeValuation value) 2 B) (mem_univ optimum))
    rw [others_eq, welfare_opt]
    simp [optimum, val_two]

private theorem vcgPayment_val (i : Fin 3) :
    vcgPayment value i = VCG.clarkePivot i (outcomeValuation value) -
      (∑ j, value j (optimum.bundle j) - value i (optimum.bundle i)) := by
  rw [← others_eq]
  show VCG.clarkePivot i (outcomeValuation value) -
      VCG.othersWelfare (outcomeValuation value) i (allocate value) = _
  rw [allocate_val]

/-- **Clarke charges `8 - 5 = 3`, `8 - 5 = 3` and `10 - 10 = 0`.** -/
theorem vcgPayments : vcgPayment value 0 = 3 ∧ vcgPayment value 1 = 3 ∧ vcgPayment value 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [vcgPayment_val, clarkePivot_zero, welfare_opt]
    simp [optimum, val_zero]
    norm_num
  · rw [vcgPayment_val, clarkePivot_one, welfare_opt]
    simp [optimum, val_one]
    norm_num
  · rw [vcgPayment_val, clarkePivot_two, welfare_opt]
    simp [optimum, val_two]

/-- The losing pair bidder pays nothing, by the general theorem as well. -/
example : vcgPayment value 2 = 0 :=
  vcgPayment_eq_zero_of_bundle_eq_empty (by rw [allocate_val]; rfl)

/-- The pivot of bidder `a` is the optimum among the other two bidders alone. -/
example : (maxWelfare fun j : {j : Fin 3 // j ≠ 0} => value j) = 8 := by
  rw [← clarkePivot_eq_maxWelfare_others, clarkePivot_zero]

/-- The pivot of the pair bidder is the optimum with its report zeroed. -/
example : maxWelfare (Function.update value 2 0) = 10 := by
  rw [← clarkePivot_eq_maxWelfare_update_zero, clarkePivot_two]

/-- Bidder `0` gets utility `5 - 3 = 2`, consistent with the general bound. -/
example : value 0 ((allocate value).bundle 0) - vcgPayment value 0 = 2 ∧
    0 ≤ value 0 ((allocate value).bundle 0) - vcgPayment value 0 := by
  refine ⟨?_, vcg_utility_nonneg value (by simp [val_zero])⟩
  rw [vcgPayments.1, allocate_val]
  simp [optimum, val_zero]
  norm_num

/-- The pair bidder cannot gain by any bundle misreport. -/
example (w : Finset (Fin 2) → ℝ) :
    value 2 ((allocate (Function.update value 2 w)).bundle 2) -
      vcgPayment (Function.update value 2 w) 2 ≤ 0 := by
  have h := allocate_truthful value 2 w
  rw [allocate_val, vcgPayments.2.2] at h
  simpa [optimum, val_two] using h

/-! ### Capstone: Walrasian prices `(4, 4)` -/

/-- The Walrasian item prices `(4, 4)`. -/
def itemPrice : Fin 2 → ℝ := fun _ => 4

/-- **Walrasian equilibrium at `(4, 4)`.** -/
theorem isWalrasian_opt : IsWalrasian value optimum.bundle itemPrice where
  disjoint := optimum.disjoint
  price_nonneg _ := by norm_num [itemPrice]
  demand i S := by
    rcases bundles S with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [value, optimum, itemPrice] <;> norm_num
  unallocated_price_eq_zero j hj := by
    fin_cases j
    · exact absurd (by simp [optimum]) (hj 0)
    · exact absurd (by simp [optimum]) (hj 1)

/-- At `(4, 4)` the pair bidder demands both nothing and the pair, but not one good alone. -/
example : ∅ ∈ demand (value 2) itemPrice ∧ {0, 1} ∈ demand (value 2) itemPrice ∧
    {0} ∉ demand (value 2) itemPrice ∧ {1} ∉ demand (value 2) itemPrice := by
  refine ⟨by simpa [optimum] using isWalrasian_opt.mem_demand 2, fun T => ?_, fun h => ?_,
    fun h => ?_⟩
  · rcases bundles T with rfl | rfl | rfl | rfl <;> norm_num [value, itemPrice]
  · have := h ∅
    norm_num [value, itemPrice] at this
  · have := h ∅
    norm_num [value, itemPrice] at this

/-- **The pair bidder is not gross substitutes.** At prices `(3, 3)` it demands the pair; after
the price of `a` rises to `6` with `b` unchanged, its only demand is the empty bundle, which
drops `b`. -/
theorem not_isGrossSubstitutes_pair : ¬ IsGrossSubstitutes (value 2) := by
  intro h
  obtain ⟨T, hT, hkeep⟩ := h ![3, 3] ![6, 3] (fun j => by fin_cases j <;> norm_num)
    (fun j => by fin_cases j <;> norm_num) {0, 1}
    (fun S => by rcases bundles S with rfl | rfl | rfl | rfl <;> norm_num [value])
  have h1 : (1 : Fin 2) ∈ T := hkeep 1 (by simp) (by simp)
  have h0 := hT ∅
  rcases bundles T with rfl | rfl | rfl | rfl
  · simp at h1
  · simp at h1
  · norm_num [value] at h0
  · norm_num [value] at h0

/-- **Item prices are not the VCG charges.** At `(4, 4)` the bundles assigned to bidders
`0`, `1` and `2` cost `4`, `4` and `0`, respectively. Both winners pay `3` under Clarke pricing. -/
theorem price_charges_ne_vcg :
    ∑ j ∈ optimum.bundle 0, itemPrice j = 4 ∧ ∑ j ∈ optimum.bundle 1, itemPrice j = 4 ∧
      ∑ j ∈ optimum.bundle 2, itemPrice j = 0 ∧
      ∑ j ∈ optimum.bundle 0, itemPrice j ≠ vcgPayment value 0 ∧
      ∑ j ∈ optimum.bundle 1, itemPrice j ≠ vcgPayment value 1 := by
  obtain ⟨p0, p1, -⟩ := vcgPayments
  refine ⟨by simp [optimum, itemPrice], by simp [optimum, itemPrice], by simp [optimum], ?_, ?_⟩
  · rw [p0]; simp [optimum, itemPrice]
  · rw [p1]; simp [optimum, itemPrice]

end MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionCapstone
