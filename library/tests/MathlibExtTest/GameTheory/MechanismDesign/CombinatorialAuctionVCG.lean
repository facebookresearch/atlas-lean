/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionVCG
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionVCG

open Finset
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

/-! ### Second-price behavior on one item -/

/-- Two bidders bid `3` and `2` for one item. -/
private noncomputable def bids (i : Fin 2) (S : Finset (Fin 1)) : ℝ :=
  if (0 : Fin 1) ∈ S then ![3, 2] i else 0

/-- Bidder `0` wins the item. -/
private def winner0 : Allocation (Fin 2) (Fin 1) :=
  ⟨![{0}, ∅], by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]⟩

/-- Bidder `1` wins the item. -/
private def winner1 : Allocation (Fin 2) (Fin 1) :=
  ⟨![∅, {0}], by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]⟩

private theorem allocate_bids : allocate bids = winner0 := by
  refine allocate_eq_of_unique fun B hB => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hB
  have hw : bids 0 (winner0.bundle 0) + bids 1 (winner0.bundle 1) = 3 := by
    simp [winner0, bids]
  rw [hw] at hB
  have h0 : (0 : Fin 1) ∈ B.bundle 0 := by
    by_contra h0
    have e0 : bids 0 (B.bundle 0) = 0 := by simp [bids, h0]
    have e1 : bids 1 (B.bundle 1) ≤ 2 := by unfold bids; split_ifs <;> norm_num
    linarith
  have h1 : (0 : Fin 1) ∉ B.bundle 1 := Finset.disjoint_left.1 (B.disjoint_bundle (by decide)) h0
  ext i x
  fin_cases i <;> fin_cases x <;> simp_all [winner0]

private theorem others_bids (A : Allocation (Fin 2) (Fin 1)) :
    VCG.othersWelfare (outcomeValuation bids) 0 A = bids 1 (A.bundle 1) := by
  have := VCG.welfare_eq (outcomeValuation bids) 0 A
  rw [welfare_outcomeValuation, Fin.sum_univ_two] at this
  simp only [outcomeValuation] at this
  linarith

/-- The winner pays the losing bid `2`, not its own bid `3`. -/
private theorem vcgPayment_bids_zero : vcgPayment bids 0 = 2 := by
  have hp : VCG.clarkePivot 0 (outcomeValuation bids) = 2 := by
    apply le_antisymm
    · refine sup'_le _ _ fun A _ => ?_
      rw [others_bids]
      unfold bids
      split_ifs <;> norm_num
    · refine le_trans (le_of_eq ?_)
        (le_sup' (fun B => VCG.othersWelfare (outcomeValuation bids) 0 B) (mem_univ winner1))
      rw [others_bids]
      simp [winner1, bids]
  show VCG.clarkePivot 0 (outcomeValuation bids) -
      VCG.othersWelfare (outcomeValuation bids) 0 (allocate bids) = 2
  rw [hp, allocate_bids, others_bids]
  simp [winner0, bids]

/-- The loser pays nothing. -/
example : vcgPayment bids 1 = 0 :=
  vcgPayment_eq_zero_of_bundle_eq_empty (by rw [allocate_bids]; rfl)

/-- No misreport gives the winner more than its truthful utility `3 - 2 = 1`. -/
example (w : Finset (Fin 1) → ℝ) :
    bids 0 ((allocate (Function.update bids 0 w)).bundle 0) -
      vcgPayment (Function.update bids 0 w) 0 ≤ 1 := by
  have h := allocate_truthful bids 0 w
  rw [allocate_bids, vcgPayment_bids_zero] at h
  have e : bids 0 (winner0.bundle 0) = 3 := by simp [winner0, bids]
  linarith

/-! ### Boundary: no automatic individual rationality for negative valuations -/

/-- A single bidder who values every bundle negatively, the empty bundle at `-1`. -/
private noncomputable def negative (_ : Fin 1) (S : Finset (Fin 1)) : ℝ :=
  if (0 : Fin 1) ∈ S then -2 else -1

/-- In this one-bidder market every bundle has negative value, so truthful VCG utility is
negative even though the bidder can receive the empty bundle. -/
example : negative 0 ((allocate negative).bundle 0) - vcgPayment negative 0 < 0 := by
  have h1 : negative 0 ((allocate negative).bundle 0) ≤ -1 := by
    unfold negative
    split_ifs <;> norm_num
  linarith [vcgPayment_nonneg negative 0]

end MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionVCG
