/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionAllocation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionAllocation

open Finset
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

/-! ### Winner determination: competing, disjoint and empty markets -/

/-- Giving one item to two bidders is not a feasible allocation. -/
example : ¬ Set.univ.PairwiseDisjoint fun _ : Fin 2 => ({0} : Finset (Fin 1)) := by
  intro h
  have := h (Set.mem_univ 0) (Set.mem_univ 1) (by decide)
  simp [Function.onFun] at this

/-- Two bidders compete for one item, worth `3` and `2`. -/
private noncomputable def competing (i : Fin 2) (S : Finset (Fin 1)) : ℝ :=
  if (0 : Fin 1) ∈ S then (if i = 0 then 3 else 2) else 0

/-- Competing demands: the optimum is the larger value, not the sum of the values. -/
example : maxWelfare competing = 3 := by
  apply le_antisymm
  · refine sup'_le _ _ fun A _ => ?_
    rw [Fin.sum_univ_two]
    by_cases h0 : (0 : Fin 1) ∈ A.bundle 0
    · have h1 : (0 : Fin 1) ∉ A.bundle 1 :=
        Finset.disjoint_left.1 (A.disjoint_bundle (by decide)) h0
      norm_num [competing, h0, h1]
    · by_cases h1 : (0 : Fin 1) ∈ A.bundle 1
      · norm_num [competing, h0, h1]
      · norm_num [competing, h0, h1]
  · let A : Allocation (Fin 2) (Fin 1) :=
      ⟨![{0}, ∅], by
        intro i _ j _ hij
        fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]⟩
    refine le_trans (le_of_eq ?_) (welfare_le_maxWelfare competing A)
    simp [A, competing, Fin.sum_univ_two]

/-- With strict competing bids, winner determination gives the good to the higher bidder. -/
example : (allocate competing).bundle 0 = {0} := by
  let best : Allocation (Fin 2) (Fin 1) :=
    ⟨![{0}, ∅], by
      intro i _ j _ hij
      fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]⟩
  have hbest : allocate competing = best := by
    apply allocate_eq_of_unique
    intro B hB
    have hw : (3 : ℝ) ≤ competing 0 (B.bundle 0) + competing 1 (B.bundle 1) := by
      simpa [Fin.sum_univ_two, best, competing] using hB
    have hwin : (0 : Fin 1) ∈ B.bundle 0 := by
      by_contra hn
      by_cases hother : (0 : Fin 1) ∈ B.bundle 1 <;> norm_num [competing, hn, hother] at hw
    have hlose : (0 : Fin 1) ∉ B.bundle 1 :=
      Finset.disjoint_left.1 (B.disjoint_bundle (by decide)) hwin
    apply Allocation.ext
    funext i
    ext j
    fin_cases j
    fin_cases i <;> simp [best, hwin, hlose]
  rw [hbest]
  rfl

/-- Two bidders want different items, worth `3` and `2`. -/
private noncomputable def separate (i : Fin 2) (S : Finset (Fin 2)) : ℝ :=
  if i ∈ S then ![3, 2] i else 0

/-- Disjoint demands: both bidders are served and the optimum is the sum. -/
example : maxWelfare separate = 5 := by
  apply le_antisymm
  · refine sup'_le _ _ fun A _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : separate 0 (A.bundle 0) ≤ 3 := by unfold separate; split_ifs <;> norm_num
    have h1 : separate 1 (A.bundle 1) ≤ 2 := by unfold separate; split_ifs <;> norm_num
    linarith
  · let A : Allocation (Fin 2) (Fin 2) :=
      ⟨![{0}, {1}], by
        intro i _ j _ hij
        fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]⟩
    refine le_trans (le_of_eq ?_) (welfare_le_maxWelfare separate A)
    simp [A, separate, Fin.sum_univ_two]
    norm_num

/-- No bidders: the empty allocation is feasible and the optimum is zero. -/
example (b : Fin 0 → Finset (Fin 2) → ℝ) : maxWelfare b = 0 := by
  apply le_antisymm
  · exact sup'_le _ _ fun A _ => by simp
  · exact le_trans (by simp) (welfare_le_maxWelfare b Allocation.empty)

/-- No items: every bidder gets the empty bundle. -/
example (b : Fin 2 → Finset (Fin 0) → ℝ) : maxWelfare b = b 0 ∅ + b 1 ∅ := by
  have hS : ∀ S : Finset (Fin 0), S = ∅ := fun S => Finset.eq_empty_of_isEmpty S
  apply le_antisymm
  · exact sup'_le _ _ fun A _ => by simp [Fin.sum_univ_two, hS]
  · exact le_trans (by simp [Fin.sum_univ_two]) (welfare_le_maxWelfare b Allocation.empty)

/-- The bundle welfare is the VCG welfare of the allocation. -/
example (b : Fin 2 → Finset (Fin 2) → ℝ) (A : Allocation (Fin 2) (Fin 2)) :
    VCG.welfare (outcomeValuation b) A = b 0 (A.bundle 0) + b 1 (A.bundle 1) := by
  rw [welfare_outcomeValuation, Fin.sum_univ_two]

/-! ### Removing a bidder -/

example (A : Allocation (Fin 3) (Fin 2)) :
    (A.clear 0).bundle 0 = ∅ ∧ (A.clear 0).bundle 1 = A.bundle 1 ∧
      (A.clear 0).bundle 2 = A.bundle 2 :=
  ⟨A.clear_bundle_self 0, A.clear_bundle_of_ne (by decide), A.clear_bundle_of_ne (by decide)⟩

/-- Restriction followed by extension removes just the absent bidder's bundle. -/
example (A : Allocation (Fin 3) (Fin 2)) (i : Fin 3) :
    Allocation.extend i (A.restrict i) = A.clear i := by
  apply Allocation.ext
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · rw [Allocation.extend_bundle_of_ne _ _ hj, Allocation.clear_bundle_of_ne _ hj]
    rfl

end MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionAllocation
