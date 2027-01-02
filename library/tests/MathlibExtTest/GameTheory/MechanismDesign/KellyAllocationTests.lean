/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.KellyAllocation
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.Kelly

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.Kelly
open MathlibExt.GameTheory.MechanismDesign.Kelly.Model
open scoped NNReal

private def linearModel : Model (Fin 2) where
  capacity := 12
  capacity_pos := by norm_num
  utility := fun _ x ↦ x

example : IsAdmissibleUtility (fun (x : ℝ) ↦ x) :=
  ⟨concaveOn_id (convex_Ici 0), strictMono_id.strictMonoOn _, differentiableOn_id⟩

-- Only the right derivative is needed at zero: the extension to negative rates can have a kink.
example : IsAdmissibleUtility (fun x : ℝ ↦ |x|) := by
  have heq : Set.EqOn (fun x : ℝ ↦ |x|) id (Set.Ici 0) := fun _ hx ↦ abs_of_nonneg hx
  refine isAdmissibleUtility_iff.mpr ⟨(concaveOn_id (convex_Ici 0)).congr heq.symm,
    ?_, continuous_abs.continuousOn, ?_, 1, ?_⟩
  · intro x hx y hy hxy
    simpa only [abs_of_nonneg hx, abs_of_nonneg hy] using hxy
  · exact contDiffOn_id.congr (heq.mono Set.Ioi_subset_Ici_self)
  · exact (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_mem (fun _ hx ↦ heq hx)
      Set.self_mem_Ici

private def unequalBids (i : Fin 2) : ℝ≥0 := if i = 0 then 2 else 6

private theorem unequalTotal : totalBid unequalBids = 8 := by
  norm_num [totalBid, unequalBids, Fin.sum_univ_two]

-- Two distinct shares distinguish proportional allocation from an equal split.
example : linearModel.price unequalBids = 2 / 3 ∧
    linearModel.allocation unequalBids 0 = 3 ∧ linearModel.allocation unequalBids 1 = 9 := by
  norm_num [price, allocation, linearModel, unequalBids, unequalTotal]

example : linearModel.payoff unequalBids 0 = 1 ∧ linearModel.payoff unequalBids 1 = 3 := by
  norm_num [payoff, allocation, linearModel, unequalBids, unequalTotal]

-- A zero total must not allocate any of the available capacity.
example (i : Fin 2) : linearModel.allocation (fun _ ↦ 0) i = 0 := by
  simp [allocation, totalBid]

private def clearingBids (i : Fin 2) : ℝ≥0 := if i = 0 then 2 else 10

private theorem clearingTotal : totalBid clearingBids = 12 := by
  norm_num [totalBid, clearingBids, Fin.sum_univ_two]

private theorem clearingPrice : linearModel.price clearingBids = 1 := by
  norm_num [price, linearModel, clearingTotal]

-- At the fixed clearing price, the linear user's utility minus its bid is zero for every bid.
private theorem competitive : linearModel.IsPriceTakingEquilibrium clearingBids := by
  constructor
  · rw [clearingPrice]
    norm_num
  · intro i w
    change (w : ℝ) / linearModel.price clearingBids - (w : ℝ) ≤
      linearModel.allocation clearingBids i - (clearingBids i : ℝ)
    rw [allocation_eq_bid_div_price, clearingPrice]
    simp

example : linearModel.IsSocialOptimum (linearModel.allocation clearingBids) :=
  linearModel.isSocialOptimum_of_isPriceTakingEquilibrium _ competitive

example : linearModel.welfare (fun i ↦ if i = 0 then 3 else 9) = 12 := by
  norm_num [welfare, VCG.welfare, linearModel, Fin.sum_univ_two]

-- The welfare maximizer must do more than satisfy the capacity constraint.
example : ¬ linearModel.IsSocialOptimum (fun _ ↦ 1) := by
  intro h
  have hbetter := h.2 (linearModel.allocation clearingBids)
    (linearModel.allocation_isFeasible clearingBids)
  norm_num [welfare, VCG.welfare, linearModel, allocation, clearingTotal, clearingBids,
    Fin.sum_univ_two] at hbetter

private def satiatedModel : Model (Fin 2) :=
  { linearModel with utility := fun i x ↦ min x (clearingBids i : ℝ) }

-- A user's utility becomes constant above the target share and is not admissible.
example : ¬ IsAdmissibleUtility (satiatedModel.utility 0) := by
  intro h
  have hmono : StrictMonoOn (satiatedModel.utility 0) (Set.Ici 0) := h.2.1
  have ha : (3 : ℝ) ∈ Set.Ici 0 := by norm_num
  have hb : (4 : ℝ) ∈ Set.Ici 0 := by norm_num
  have hlt := hmono ha hb (by norm_num)
  norm_num [satiatedModel, clearingBids, min_def] at hlt

private theorem satiatedCompetitive : satiatedModel.IsPriceTakingEquilibrium clearingBids := by
  have hp : satiatedModel.price clearingBids = 1 := clearingPrice
  have ha (i : Fin 2) : satiatedModel.allocation clearingBids i = (clearingBids i : ℝ) := by
    rw [allocation_eq_bid_div_price, hp, div_one]
  refine ⟨by rw [hp]; norm_num, ?_⟩
  intro i w
  rw [payoff, hp, ha, div_one]
  change min (w : ℝ) ↑(clearingBids i) - (w : ℝ) ≤
    min (clearingBids i : ℝ) ↑(clearingBids i) - (clearingBids i : ℝ)
  rw [min_self, sub_self, sub_nonpos]
  exact min_le_left _ _

example : satiatedModel.IsSocialOptimum (satiatedModel.allocation clearingBids) :=
  satiatedModel.isSocialOptimum_of_isPriceTakingEquilibrium _ satiatedCompetitive

-- The same bid profile is not a Nash equilibrium: user 0 can bid 1, get 12/11, and pay 1.
private theorem reducedTotal : totalBid (Function.update clearingBids 0 1) = 11 := by
  norm_num [totalBid, Fin.sum_univ_two, clearingBids]

private theorem profitable : linearModel.payoff clearingBids 0 <
    linearModel.payoff (Function.update clearingBids 0 1) 0 := by
  norm_num [payoff, allocation, linearModel, clearingTotal, reducedTotal, clearingBids]

-- The same bid of 1 is worth more at the induced price than at the original price.
example : linearModel.payoffAtPrice (linearModel.price clearingBids) 0 1 <
    linearModel.payoffAtPrice (linearModel.price (Function.update clearingBids 0 1)) 0 1 := by
  rw [← payoff_update_eq_payoffAtPrice]
  exact (competitive.2 0 1).trans_lt profitable

example : ¬ linearModel.IsPriceAnticipatingEquilibrium clearingBids := by
  intro h
  exact (not_le_of_gt profitable) ((linearModel.isPriceAnticipatingEquilibrium_iff _).mp h 0 1)

end MathlibExtTest.GameTheory.MechanismDesign.Kelly
