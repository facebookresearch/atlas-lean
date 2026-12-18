/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.BooleanFunctions.DecisionDepthInfluence
import Mathlib.Tactic.NormNum

namespace CSLibExtTest.Complexity.BooleanFunctions.DecisionDepthInfluence

open BooleanCube StatMech.OSSS DecisionTree Finset
open scoped BigOperators

-- Short-circuit AND: if bit 0 is true, read bit 1; otherwise terminate immediately.
private def shortAnd : DecisionTree (Fin 2) := .node 0 (.node 1 (.leaf true) (.leaf false)) (.leaf false)

private lemma and_eval (x : BoolCube 2) : shortAnd.eval x = (x 0 && x 1) := by
  cases h : x 0 <;> simp [shortAnd, eval, h]

private lemma and_mono : Monotone shortAnd.eval := by
  intro x y h
  rw [and_eval, and_eval]
  exact (show ∀ a b c d : Bool, a ≤ c → b ≤ d → (a && b) ≤ (c && d) by decide)
    _ _ _ _ (h 0) (h 1)

-- The query count is genuinely input-dependent; its exact mean is 3/2, not worst-case depth 2.
example : boolTotalInfluence (fun x => cubeVal (shortAnd.eval x)) ^ 2 ≤ 3 / 2 := by
  apply (sq_boolTotalInfluence_le_expect_card_queried shortAnd and_mono).trans_eq
  rw [Fintype.expect_eq_sum_div_card, card_boolCube]
  have hc : (∑ x : BoolCube 2, (shortAnd.queried x).card) = 6 := by decide
  norm_num [← Nat.cast_sum, hc]

-- Reading the same coordinate twice does not increase the distinct-query count.
private def twice : DecisionTree (Fin 1) := .node 0 (.node 0 (.leaf true) (.leaf false)) (.leaf false)

example (x : BoolCube 1) : twice.queried x = {0} := by
  cases h : x 0 <;> simp [twice, queried, h]

end CSLibExtTest.Complexity.BooleanFunctions.DecisionDepthInfluence
