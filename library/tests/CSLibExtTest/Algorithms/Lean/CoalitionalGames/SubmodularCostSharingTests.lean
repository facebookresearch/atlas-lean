/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CoalitionalGames.SubmodularCostSharing
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for submodular cost-sharing games

* The fixed-cost game on three agents, in which every nonempty coalition costs `1`, is
  submodular, so its cost is a submodular set function.
* In that game the equal split `1/3` is core-feasible on all agents and makes the grand coalition
  tight, so it lies in the `1`-core; charging one agent the whole cost makes that agent's
  coalition tight.
* The game on two agents in which a coalition of `k` agents costs `k ^ 2` is not submodular.
-/

open Finset MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.ApproximateCore
open Cslib.Algorithms.Lean.CoalitionalGames
open Cslib.Algorithms.Lean.MaxNTimesCoverage (IsSubmodular)

namespace CSLibExtTest.Algorithms.Lean.CoalitionalGames.SubmodularCostSharing

open Classical in
-- The fixed-cost game: every nonempty coalition costs `1`.
private noncomputable def fixedCost : CoopGame (Fin 3) where
  charFun S := if S = ∅ then 0 else 1
  empty := by simp

private theorem fixedCost_coe (S : Finset (Fin 3)) :
    fixedCost.charFun ↑S = if S = ∅ then 0 else 1 := by
  classical
  simp [fixedCost, Finset.coe_eq_empty]

private theorem fixedCost_submodular : (submodularCostSharingGame fixedCost).1.1 := by
  refine (submodularCostSharingGame fixedCost).2.1.mpr fun S T => ?_
  simp only [fixedCost_coe]
  by_cases hS : S = ∅
  · subst hS
    simp
  by_cases hT : T = ∅
  · subst hT
    simp [hS]
  have hST : S ∪ T ≠ ∅ := fun h => hS (Finset.union_eq_empty.mp h).1
  simp only [hST, hS, hT, ↓reduceIte]
  split_ifs <;> norm_num

example : IsSubmodular fun S : Finset (Fin 3) => fixedCost.charFun ↑S :=
  (submodularCostSharingGame fixedCost).2.2.1.mp fixedCost_submodular

private theorem equalSplit_coreFeasible :
    (submodularCostSharingGame fixedCost).1.2.1 univ fun _ => 1 / 3 := by
  refine ((submodularCostSharingGame fixedCost).2.2.2.1 _ _).mpr fun S _ => ?_
  rw [fixedCost_coe, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hS
  · simp [hS]
  · have hcard : (S.card : ℝ) ≤ 3 := by exact_mod_cast (card_le_univ S).trans (by simp)
    linarith

private theorem equalSplit_tight :
    (submodularCostSharingGame fixedCost).1.2.2 univ fun _ => 1 / 3 := by
  refine ((submodularCostSharingGame fixedCost).2.2.2.2.1 _ _).mpr ?_
  rw [fixedCost_coe]
  simp only [univ_nonempty.ne_empty, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

example : IsGammaCore fixedCost 1 fun _ => 1 / 3 :=
  ((submodularCostSharingGame fixedCost).2.2.2.2.2 _).mp ⟨equalSplit_coreFeasible, equalSplit_tight⟩

example : (submodularCostSharingGame fixedCost).1.2.2 {0} fun j => if j = 0 then 1 else 0 := by
  refine ((submodularCostSharingGame fixedCost).2.2.2.2.1 _ _).mpr ?_
  rw [fixedCost_coe]
  simp

open Classical in
-- The squared-size game on two agents: a coalition of `k` agents costs `k ^ 2`.
private noncomputable def squaredSize : CoopGame (Fin 2) where
  charFun S := (Set.ncard S : ℝ) ^ 2
  empty := by simp

example : ¬ (submodularCostSharingGame squaredSize).1.1 := by
  intro h
  have h' := (submodularCostSharingGame squaredSize).2.1.mp h {0} {1}
  have h01 : ({0} : Finset (Fin 2)) ∪ {1} = univ := by decide
  have h01' : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
  rw [h01, h01'] at h'
  simp [squaredSize] at h'
  norm_num at h'

end CSLibExtTest.Algorithms.Lean.CoalitionalGames.SubmodularCostSharing
