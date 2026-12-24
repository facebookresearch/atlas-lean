/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.OperationsResearch.FacilityLocation.CostSharingGame
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the cooperative facility location game

The cost of a coalition is read off the public characterization `isLeast_costGame_charFun`: one
agent served by a cheap facility at distance `0`, and two agents sharing a single facility, where
subadditivity is strict. The facility location optimum of the one-agent coalition follows from
`costGame_charFun_eq_opt`. With a negative opening cost the game is defined but not subadditive,
so the theorem's nonnegativity hypothesis is needed. An instance with all costs `0` is metric, and
an instance whose connection costs break the triangle inequality is not.
-/

namespace DomainsTest.OperationsResearch.FacilityLocation.CostSharingGame

open Finset Domains.OperationsResearch.FacilityLocation

-- Two facilities with opening costs `1` and `2`; agent `0` is at distances `0` and `4` from them,
-- agent `1` at distances `3` and `1`.
private noncomputable def twoByTwo : FacilityLocationInstance (Fin 2) (Fin 2) where
  openingCost := ![1, 2]
  connectionCost := ![![0, 3], ![4, 1]]

private theorem twoByTwo_openingCost_nonneg (i : Fin 2) : 0 ≤ twoByTwo.openingCost i := by
  fin_cases i <;> norm_num [twoByTwo]

private theorem twoByTwo_connectionCost_nonneg (i j : Fin 2) :
    0 ≤ twoByTwo.connectionCost i j := by
  fin_cases i <;> fin_cases j <;> norm_num [twoByTwo]

-- Agent `0` alone pays `1`: opening facility `0` costs `1` and connects it at distance `0`, and
-- opening any nonempty set of facilities costs at least `1`.
private theorem twoByTwo_charFun_zero :
    twoByTwo.costGame.charFun ({0} : Finset (Fin 2)) = 1 := by
  refine (twoByTwo.isLeast_costGame_charFun {0} (singleton_nonempty 0)).unique
    ⟨⟨⟨{0}, singleton_nonempty 0⟩, by simp [twoByTwo]⟩, ?_⟩
  rintro _ ⟨⟨F, i, hi⟩, rfl⟩
  have h1 : 1 ≤ twoByTwo.openingCost i := by fin_cases i <;> norm_num [twoByTwo]
  have h2 : twoByTwo.openingCost i ≤ ∑ k ∈ F, twoByTwo.openingCost k :=
    single_le_sum (fun k _ => twoByTwo_openingCost_nonneg k) hi
  have h3 : 0 ≤ ∑ j ∈ ({0} : Finset (Fin 2)),
      F.inf' ⟨i, hi⟩ fun k => twoByTwo.connectionCost k j :=
    sum_nonneg fun j _ => le_inf' _ _ fun k _ => twoByTwo_connectionCost_nonneg k j
  simp only
  linarith

-- The empty coalition pays nothing.
example : twoByTwo.costGame.charFun ∅ = 0 := twoByTwo.costGame.empty

-- The integral facility location optimum for agent `0` alone is the game's cost `1`.
example : opt twoByTwo.openingCost
    (fun i (j : ({0} : Finset (Fin 2))) => twoByTwo.connectionCost i j) IntegralFeasible = 1 := by
  rw [← twoByTwo.costGame_charFun_eq_opt twoByTwo_openingCost_nonneg
    twoByTwo_connectionCost_nonneg, twoByTwo_charFun_zero]
  rfl

-- Subadditivity for the coalitions of the first instance.
example : twoByTwo.costGame.charFun (({0} : Set (Fin 2)) ∪ {1}) ≤
    twoByTwo.costGame.charFun {0} + twoByTwo.costGame.charFun {1} :=
  twoByTwo.costGame_charFun_union_le twoByTwo_openingCost_nonneg twoByTwo_connectionCost_nonneg _ _

-- One facility with opening cost `a` and two agents at distance `0` from it.
private noncomputable def sharedFacility (a : ℝ) : FacilityLocationInstance (Fin 1) (Fin 2) where
  openingCost _ := a
  connectionCost _ _ := 0

-- Every nonempty coalition opens the single facility and pays `a`.
private theorem sharedFacility_charFun (a : ℝ) (T : Finset (Fin 2)) (hT : T.Nonempty) :
    (sharedFacility a).costGame.charFun T = a := by
  refine ((sharedFacility a).isLeast_costGame_charFun T hT).unique
    ⟨⟨⟨{0}, singleton_nonempty 0⟩, by simp [sharedFacility]⟩, ?_⟩
  rintro _ ⟨⟨F, i, hi⟩, rfl⟩
  have hF : F = {0} := by
    ext k
    fin_cases k
    fin_cases i
    simpa using hi
  subst hF
  simp [sharedFacility]

-- Sharing the facility makes subadditivity strict: together the two agents pay `5`, alone `5` each.
example : (sharedFacility 5).costGame.charFun ↑(({0} : Finset (Fin 2)) ∪ {1}) <
    (sharedFacility 5).costGame.charFun ({0} : Finset (Fin 2)) +
      (sharedFacility 5).costGame.charFun ({1} : Finset (Fin 2)) := by
  rw [sharedFacility_charFun _ (({0} : Finset (Fin 2)) ∪ {1}) ⟨0, by simp⟩,
    sharedFacility_charFun _ {0} (singleton_nonempty 0),
    sharedFacility_charFun _ {1} (singleton_nonempty 1)]
  norm_num

-- With the negative opening cost `-5` the game is defined but not subadditive: together the two
-- agents pay `-5`, more than the `-10` they pay alone.
example : (sharedFacility (-5)).costGame.charFun ({0} : Finset (Fin 2)) +
      (sharedFacility (-5)).costGame.charFun ({1} : Finset (Fin 2)) <
    (sharedFacility (-5)).costGame.charFun ↑(({0} : Finset (Fin 2)) ∪ {1}) := by
  rw [sharedFacility_charFun _ (({0} : Finset (Fin 2)) ∪ {1}) ⟨0, by simp⟩,
    sharedFacility_charFun _ {0} (singleton_nonempty 0),
    sharedFacility_charFun _ {1} (singleton_nonempty 1)]
  norm_num

-- An instance whose costs all vanish is metric: the zero pseudometric extends them.
private def zeroCosts : FacilityLocationInstance (Fin 2) (Fin 2) where
  openingCost _ := 0
  connectionCost _ _ := 0

example : zeroCosts.IsMetric := zeroCosts.isMetric_iff.2 ⟨⊥, fun _ _ => by simp [zeroCosts]⟩

-- Facility `0` is far from agent `0` but near agent `1`, and facility `1` is near both agents. No
-- pseudometric has these distances: going from facility `0` to agent `0` through agent `1` and
-- facility `1` costs `0`.
private noncomputable def farPair : FacilityLocationInstance (Fin 2) (Fin 2) where
  openingCost _ := 0
  connectionCost := ![![3, 0], ![0, 0]]

example : ¬ farPair.IsMetric := by
  rw [farPair.isMetric_iff]
  rintro ⟨ρ, hρ⟩
  have h1 := ρ.triangle (.inl 0) (.inr 1) (.inr 0)
  have h2 := ρ.triangle (.inr 1) (.inl 1) (.inr 0)
  have h3 := ρ.symm (.inr 1) (.inl 1)
  have e00 := hρ 0 0
  have e01 := hρ 0 1
  have e10 := hρ 1 0
  have e11 := hρ 1 1
  simp [farPair] at e00 e01 e10 e11
  linarith

end DomainsTest.OperationsResearch.FacilityLocation.CostSharingGame
