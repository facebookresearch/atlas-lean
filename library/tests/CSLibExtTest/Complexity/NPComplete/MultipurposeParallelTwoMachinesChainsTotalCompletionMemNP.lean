/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletionMemNP

/-!
# Tests for the two-machine chain scheduling verifier

Exercise the decoded checks, including transitive arcs, a fork, a missing job and a bad total.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

open MetaMathlibExt.BitstringEncoding

private def threeJobs (arcs : List (ℕ × ℕ)) : Input :=
  ((2, [[(2, [1])], [(1, [2])], [(1, [1])]], 9), arcs)

private def witness (last : ℕ) : Cert :=
  (3, [0, 1, 2], [(1, 0, 2, 2, [1, 2]), (2, 2, 3, 5, [2]), (1, 3, 4, last, [])])

-- The redundant arc from 0 to 2 does not give 0 two immediate successors.
private theorem redundant : accepts (threeJobs [(0, 1), (1, 2), (0, 2)]) (witness 9) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold shape indices; decide
  · unfold schedule mach start finish total row op; decide
  · unfold closure reaches row; decide
  · simp [chains, cover, reaches, row, witness, List.getD_eq_getElem?_getD]

example : multipurposeParallelTwoMachinesChainsTotalCompletionDec
    (bitEncode (threeJobs [(0, 1), (1, 2), (0, 2)])) = true := by
  simpa only [multipurposeParallelTwoMachinesChainsTotalCompletionDec, bitDecode_bitEncode,
    decide_eq_true_eq] using sound redundant

-- The same reachability table cannot be used when the second arc is absent.
example : ¬ closure (threeJobs [(0, 1), (0, 2)]) (witness 9) := by
  unfold closure reaches row
  decide

-- The true table of a fork is not a union of chains.
example : ¬ chains (3, [0, 1, 2], [(1, 0, 2, 2, [1, 2]), (2, 2, 3, 5, []),
    (1, 3, 4, 9, [])]) := by
  intro h
  have he := (h 0 (by simp) 1 (by simp) 2 (by simp)).1
  unfold cover reaches row at he
  exact absurd (he (by decide) (by decide)) (by decide)

example : ¬ indices 3 [0, 2] := by unfold indices; decide

example : ¬ schedule (threeJobs [(0, 1), (1, 2)]) (witness 8) := by
  unfold schedule mach start finish total row op
  decide

example : accepts ((2, [], 0), []) (0, [], []) := by
  simp [accepts, shape, indices, schedule, closure, chains]

-- A truncated input has no bounded witness for the verifier furnished by the theorem.
example : ∃ p : Polynomial ℕ, ∃ v : List Bool × List Bool → Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    ¬ ∃ w, List.length w ≤ p.eval 1 ∧ v ([true], w) = true := by
  obtain ⟨p, v, hv, hs⟩ := multipurposeParallelTwoMachinesChainsTotalCompletion_mem_NP
  refine ⟨p, v, hv, fun h => ?_⟩
  have h' := (hs [true]).mpr h
  have hd : bitDecode (α := Input) [true] = none := rfl
  simp [multipurposeParallelTwoMachinesChainsTotalCompletionDec, hd] at h'

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion
