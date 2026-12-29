/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeDedicatedProcessorSchedulingMemNP

/-!
# 3-DEDICATED PROCESSOR SCHEDULING NP membership tests

Three tasks share processors in a chain: the first runs on processors `0` and `1`, the second on
`1` and `2`, the third on `2`. They fit in makespan `5` but not in makespan `4`. The tests decide
both instances, and evaluate the certificate check of the membership proof on a schedule, on three
faulty certificates and on a malformed instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling

open MetaMathlibExt.BitstringEncoding

-- Tasks of lengths `2`, `3` and `1` on the processors `{0, 1}`, `{1, 2}` and `{2}`.
private abbrev chainTasks : List (ℕ × List ℕ) := (2, [0, 1]) :: (3, [1, 2]) :: [(1, [2])]

-- The chain with the makespan bound `K`.
private abbrev chain (K : ℕ) : ThreeDedicatedProcessorSchedulingInstance := (chainTasks, K)

-- In a schedule, two different tasks with a common processor take at most the bound together.
private theorem length_add_le_of_meet {i : ThreeDedicatedProcessorSchedulingInstance}
    (h : ThreeDedicatedProcessorSchedulingFeasible i) {j j' : Fin i.1.length} (hne : j ≠ j')
    (hs : ∃ k ∈ (i.1.get j).2, k ∈ (i.1.get j').2) : (i.1.get j).1 + (i.1.get j').1 ≤ i.2 := by
  obtain ⟨s, hK, hdis⟩ := h
  have := hK j
  have := hK j'
  rcases hdis j j' hne hs with h | h <;> omega

-- The first two tasks share processor `1` and need `2 + 3` units of time, more than `4`.
private theorem chain_four_infeasible : ¬ ThreeDedicatedProcessorSchedulingFeasible (chain 4) :=
  fun h => absurd (length_add_le_of_meet h (j := ⟨0, by decide⟩) (j' := ⟨1, by decide⟩)
    (by decide) ⟨1, by decide, by decide⟩) (by decide)

-- Makespan `5` is reached with the starts `0`, `2` and `0` (the third task runs before the
-- second, which follows the first); makespan `4` is not.
example : threeDedicatedProcessorSchedulingDec (bitEncode (chain 5)) = true ∧
    threeDedicatedProcessorSchedulingDec (bitEncode (chain 4)) = false := by
  have h₅ : ThreeDedicatedProcessorSchedulingFeasible (chain 5) :=
    ⟨fun j => [0, 2, 0].getD j 0, by decide, by decide⟩
  constructor <;> simp [threeDedicatedProcessorSchedulingDec, bitDecode_bitEncode, WellFormed, h₅,
    chain_four_infeasible]

-- The check accepts the runs `(0, 2)`, `(2, 5)` and `(0, 1)` with the index list `[2, 0, 1]`.
example : check (chain 5) ([(0, 2), (2, 5), (0, 1)], 3, [2, 0, 1]) = true := by
  decide

-- It rejects runs in which the first two tasks overlap on processor `1`, an index list that
-- repeats a task, and a finish that is not the start plus the length.
example : check (chain 5) ([(0, 2), (1, 4), (0, 1)], 3, [0, 1, 2]) = false ∧
    check (chain 5) ([(0, 2), (2, 5), (0, 1)], 3, [0, 0, 1]) = false ∧
    check (chain 5) ([(0, 2), (2, 4), (0, 1)], 3, [0, 1, 2]) = false := by
  decide

-- By soundness, no certificate passes for makespan `4`.
example (c : List (ℕ × ℕ) × ℕ × List ℕ) : check (chain 4) c = false := by
  cases h : check (chain 4) c
  · rfl
  · exact absurd (check_sound h).2 chain_four_infeasible

-- No certificate passes for a task that lists processor `2` twice.
example (c : List (ℕ × ℕ) × ℕ × List ℕ) :
    check (([(2, [2, 0, 2])], 3) : ThreeDedicatedProcessorSchedulingInstance) c = false :=
  rfl

end MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling
