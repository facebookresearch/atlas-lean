/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DecisionTreeMemNP

/-!
# DECISION TREE NP membership tests

The tests decide three objects with the tests `[false, true, true]` and `[false, false, true]`
and the bound `5` (accepted by a tree with leaves at the depths `1`, `2` and `2`), the same objects
with the first test only (rejected: no test separates the objects `1` and `2`), and one object with
no test (accepted by a single leaf).
-/

namespace CSLibExtTest.Complexity.NPComplete.DecisionTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DecisionTree

-- The objects `0`, `1` and `2`: the first test sets object `0` apart and the second one object `2`.
private abbrev three : DecisionTreeInstance := (3, [[false, true, true], [false, false, true]], 5)

-- The objects `0`, `1` and `2` with the first test only.
private abbrev threeOneTest : DecisionTreeInstance := (3, [[false, true, true]], 5)

-- Asking the first test, and then the second one for the objects `1` and `2`.
example : decisionTreeDec (bitEncode three) = true := by
  have hw : WellFormed three := ⟨by decide, by decide⟩
  have hf : DecisionTreeFeasible three :=
    ⟨.node 0 (.leaf 0) (.node 1 (.leaf 1) (.leaf 2)), by simp only [Identifies]; decide, by decide⟩
  simp [decisionTreeDec, bitDecode_bitEncode, hw, hf]

-- No tree identifies the objects `1` and `2` with the first test only: the test does not separate
-- them, so every vertex keeps both objects on its `1`-side.
private theorem not_identifies_pair : ∀ tr : Tree, ¬ Identifies threeOneTest {1, 2} tr
  | .leaf x, h => by
    have hc := congrArg Finset.card (h : ({1, 2} : Finset ℕ) = {x})
    rw [Finset.card_singleton] at hc
    exact absurd hc (by decide)
  | .node t z o, h => by
    obtain ⟨ht, -, ho⟩ := h
    obtain rfl : t = 0 := by simpa using ht
    have hs : ({1, 2} : Finset ℕ).filter (fun x => test threeOneTest 0 x = true) = {1, 2} := by
      decide
    rw [hs] at ho
    exact not_identifies_pair o ho

-- The first test sends the objects `1` and `2` to the same side.
example : decisionTreeDec (bitEncode threeOneTest) = false := by
  have hf : ¬ DecisionTreeFeasible threeOneTest := by
    rintro ⟨tr, hid, -⟩
    change Identifies threeOneTest (Finset.range 3) tr at hid
    cases tr with
    | leaf x =>
      have hc := congrArg Finset.card (hid : Finset.range 3 = {x})
      rw [Finset.card_singleton] at hc
      exact absurd hc (by decide)
    | node t z o =>
      obtain ⟨ht, -, ho⟩ := hid
      obtain rfl : t = 0 := by simpa using ht
      have hs : (Finset.range 3).filter (fun x => test threeOneTest 0 x = true) = {1, 2} := by
        decide
      rw [hs] at ho
      exact not_identifies_pair o ho
  simp [decisionTreeDec, bitDecode_bitEncode, hf]

-- One object and no test: a single leaf at depth `0`.
example : decisionTreeDec (bitEncode ((1, [], 1) : DecisionTreeInstance)) = true := by
  have hw : WellFormed ((1, [], 1) : DecisionTreeInstance) := ⟨by decide, by decide⟩
  have hf : DecisionTreeFeasible ((1, [], 1) : DecisionTreeInstance) :=
    ⟨.leaf 0, by simp only [Identifies]; decide, by decide⟩
  simp [decisionTreeDec, bitDecode_bitEncode, hw, hf]

end CSLibExtTest.Complexity.NPComplete.DecisionTreeMemNP
