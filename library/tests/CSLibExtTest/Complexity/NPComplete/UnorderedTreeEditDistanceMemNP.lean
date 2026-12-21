/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.UnorderedTreeEditDistanceMemNP

/-!
# Tests for unordered tree edit certificates
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance

example : unorderedTreeEditDistanceDec ∈ Cslib.Complexity.NP := unorderedTreeEditDistance_mem_NP

-- Deleting the root promotes its child to a root. The last map renames the target's nodes.
example : Check ([(0, 9), (1, 4), (2, 7)], [(2, 7), (0, 4)], 1)
    (1, [1, 0], [([(0, 9), (1, 4), (2, 7)], [0, 1, 2], [0, 1, 2], 0),
      ([(0, 4), (1, 7)], [0, 1], [0, 1, 0], 0)]) := by
  refine ⟨by decide, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Rooted; decide
  · unfold Rooted; decide
  · unfold Ranked; decide
  · unfold Ranked; decide
  · intro j _ hj
    have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    right; left
    unfold DelOk Link
    decide
  · unfold MapOk Link; decide

-- The same map witnesses insertion in the opposite direction.
example : StepOk [(0, 4), (1, 7)] [(0, 9), (1, 4), (2, 7)] [0, 1, 2] 0 := by
  right; right
  unfold DelOk Link
  decide

-- Two nodes with the same label cannot be mapped to the same node.
example : ¬ MapOk [(0, 5), (0, 5)] [(0, 5), (0, 5)] [0, 0, 0] 0 := by
  unfold MapOk Link
  decide

-- A relabel is allowed for one step, but not for a final isomorphism.
example : StepOk [(0, 5)] [(0, 6)] [0, 0] 0 ∧ ¬ MapOk [(0, 5)] [(0, 6)] [0, 0] 0 := by
  constructor
  · left; unfold MapOk Link; decide
  · unfold MapOk Link; decide

-- No choice of ranks hides a self-loop.
example (r : List ℕ) : ¬ Ranked [(1, 5)] r := by
  intro h
  exact lt_irrefl _ (h.2 0 (by decide) 0 (by decide) rfl)

end MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance
