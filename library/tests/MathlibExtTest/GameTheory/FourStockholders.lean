/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FourStockholders
import Mathlib.Tactic

open MathlibExt.GameTheory FourStockholders ShapleyValue BondarevaShapleyWanted
open Nucleolus LeastCoreWanted

namespace MathlibExtTest.GameTheory.FourStockholders

-- At quota six, balancing each three-player coalition alone would give a lower bound of a
-- quarter; it is not feasible. At a third, the optimum is attained and it is unique.
example : ¬ (strongEpsilonCore (game 6 (by decide)) (1 / 4)).Nonempty ∧
    (![0, 1 / 3, 1 / 3, 1 / 3] : Fin 4 → ℝ) ∈ strongEpsilonCore (game 6 (by decide)) (1 / 3) := by
  rw [least_core.1, least_core.2.1]; norm_num

-- The holder of four shares is the only veto holder at quota seven. At eight the holder
-- of three also has a veto, and splitting the unit between them is a core allocation.
example : IsCoreAllocation (game 7 (by decide)) ![0, 0, 0, 1] ∧
    ¬ IsCoreAllocation (game 7 (by decide)) ![0, 0, 1, 0] ∧
    IsCoreAllocation (game 8 (by decide)) ![0, 0, 1 / 2, 1 / 2] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(quota_core 7 (by decide)).1]; norm_num [Fin.sum_univ_four, Fin.forall_fin_succ]
  · intro h; have e := ((quota_core 7 (by decide)).1 _).mp h
    have hz := e.2.2 2 (by decide); norm_num at hz
  · rw [(quota_core 8 (by decide)).1]; norm_num [Fin.sum_univ_four, Fin.forall_fin_succ]

-- Beyond ten, grand worth is zero: nonemptiness does not mean a positive unit is distributed.
example (x : Fin 4 → ℝ) : IsCoreAllocation (game 11 (by decide)) x ↔ x = 0 := by
  simpa using (quota_core 11 (by decide)).1 x

-- A concrete coalition blocks the Shapley vector even at the optimal common tolerance.
example : shapleyFormula (game 6 (by decide)) ∉ strongEpsilonCore (game 6 (by decide)) (1 / 3) := by
  rintro ⟨_, stable⟩
  have h := stable ({0, 1, 2} : Finset (Fin 4)) (by decide)
  rw [shapley_shortfall.2.2] at h; norm_num at h

-- Uniqueness at the threshold: a nearby efficient allocation is not feasible at one third
-- (the coalition of the holders of three and four shares has excess 5/12).
example : (![1 / 12, 1 / 3, 1 / 4, 1 / 3] : Fin 4 → ℝ) ∉
    strongEpsilonCore (game 6 (by decide)) (1 / 3) := by
  rintro ⟨_, stable⟩
  have h := stable ({2, 3} : Finset (Fin 4)) (by decide)
  rw [excess, game, WeightedVoting.weightedGame_charFun_coe] at h
  norm_num [Finset.sum_pair] at h

-- An efficient allocation with a negative coordinate is feasible at 5/12: the slack sets do
-- not impose individual rationality.
example : (![-1 / 12, 5 / 12, 1 / 3, 1 / 3] : Fin 4 → ℝ) ∈
    strongEpsilonCore (game 6 (by decide)) (5 / 12) := by
  have hq : ∀ S : Finset (Fin 4), (if 6 ≤ ∑ j ∈ S, (j.val + 1) then (1 : ℚ) else 0) -
      ∑ i ∈ S, (![-1 / 12, 5 / 12, 1 / 3, 1 / 3] : Fin 4 → ℚ) i ≤ 5 / 12 := by decide +kernel
  have hx : ∀ i, (![-1 / 12, 5 / 12, 1 / 3, 1 / 3] : Fin 4 → ℝ) i =
      ((![-1 / 12, 5 / 12, 1 / 3, 1 / 3] : Fin 4 → ℚ) i : ℝ) := by
    intro i; fin_cases i <;> norm_num
  refine ⟨?_, fun S _ => ?_⟩
  · change ∑ i, _ = _
    rw [game, WeightedVoting.weightedGame_charFun_univ]; norm_num [Fin.sum_univ_four]
  · have hS := hq S
    rw [excess, game, WeightedVoting.weightedGame_charFun_coe]; simp_rw [hx]
    rw [← Rat.cast_sum]
    split_ifs at hS ⊢ <;>
    · have h := (Rat.cast_le (K := ℝ)).mpr hS
      push_cast at h ⊢; linarith

#print axioms MathlibExt.GameTheory.FourStockholders.balanced_obstruction
#print axioms MathlibExt.GameTheory.FourStockholders.least_core
#print axioms MathlibExt.GameTheory.FourStockholders.shapley_shortfall

end MathlibExtTest.GameTheory.FourStockholders
