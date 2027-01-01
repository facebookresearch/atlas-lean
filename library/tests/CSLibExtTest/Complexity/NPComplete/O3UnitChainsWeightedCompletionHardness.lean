/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletionHardness
import all CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion.Internal.PolyTime
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import Mathlib.Tactic.IntervalCases

/-!
# Three-machine open-shop reduction tests

These examples check the reduction on a valid triple, an impossible target, the empty input
and a malformed length, as well as its public consequence for languages in NP.
-/

namespace CSLibExtTest.Complexity.NPComplete.O3UnitChainsWeightedCompletionHardness

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
open Internal.Windows

example : Cslib.Complexity.NPHard o3UnitChainsWeightedCompletionDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_o3UnitChainsWeightedCompletion

private noncomputable def accepts (i : Input) : Bool :=
  o3UnitChainsWeightedCompletionDec (bitEncode (chooseShop (data i) (data i).cells))

example : accepts ([1, 2, 3], 6) = true := by
  apply (correct _).mpr
  refine ⟨rfl, [0, 0, 0], rfl, ?_, ?_⟩
  · intro j hj
    change j < 3 at hj
    interval_cases j <;> decide
  · intro t ht
    change t < 1 at ht
    interval_cases t; decide

example : accepts ([1, 2, 3], 7) ≠ true := by
  intro h
  obtain ⟨_, ys, _, hlt, hb⟩ := (correct _).mp h
  have hz (i : ℕ) (hi : i < 3) : ys.getD i 0 = 0 := by
    have h : ys.getD i 0 < 1 := hlt i hi
    omega
  have hs := (hb 0 (by decide)).2
  change (∑ j ∈ Finset.range 3, if ys.getD j 0 = 0 then [1, 2, 3].getD j 0 else 0) = 7 at hs
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hz 0 (by decide),
    hz 1 (by decide), hz 2 (by decide), ↓reduceIte] at hs
  exact (by decide : ¬ (0 + 1 + 2 + 3 = 7)) hs

example : accepts ([], 5) = true := by
  apply (correct _).mpr
  exact ⟨rfl, [], rfl, fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

example : accepts ([4, 5], 9) ≠ true := fun h => (by decide : ¬ (2 % 3 = 0)) ((correct _).mp h).1

end CSLibExtTest.Complexity.NPComplete.O3UnitChainsWeightedCompletionHardness
