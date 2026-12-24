/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringGreedy

/-!
# Tests for GREEDY's 4-approximation

Two maximum-overlap choices on the same three words lead to results of different lengths.
-/

namespace CSLibExtTest.Biology.ComputationalBiology.ShortestSuperstringGreedy

open WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted

private abbrev words := ["x00".toList, "000".toList, "00y".toList]

-- Bypassing `000` leaves a self-overlap of two but no overlap with `x00y` in either direction.
private theorem longRun : GreedyReaches words "x00y000".toList :=
  .step _ 0 2 (by decide) (by decide) _ <|
    show GreedyReaches ["x00y".toList, "000".toList] _ from
    .step _ 0 1 (by decide) (by decide) _ <|
    show GreedyReaches ["x00y000".toList] _ from .single _

private theorem shortRun : GreedyReaches words "x000y".toList :=
  .step _ 0 1 (by decide) (by decide) _ <|
    show GreedyReaches ["x000".toList, "00y".toList] _ from
    .step _ 0 1 (by decide) (by decide) _ <|
    show GreedyReaches ["x000y".toList] _ from .single _

-- The guarantee applies to both results, including the strictly longer one.
example : ∀ r ∈ ["x00y000".toList, "x000y".toList],
    IsSuperstring r words ∧ r.length ≤ 4 * optLength words := by
  intro r hr
  apply greedy_le_four_opt words (by decide) (by decide) (by unfold SubstringFree; decide)
  rcases List.mem_cons.mp hr with rfl | hs
  · exact longRun
  · rw [List.mem_singleton.mp hs]; exact shortRun

-- The long result is not optimal: the short result witnesses an upper bound of five.
example : optLength words < "x00y000".toList.length := by
  have hs := (greedy_le_four_opt words (by decide) (by decide) (by unfold SubstringFree; decide)
    _ shortRun).1
  have hle : optLength words ≤ 5 := Nat.sInf_le ⟨_, hs, by decide⟩
  exact lt_of_le_of_lt hle (by decide)

-- A nonempty input may contain the empty word as its only member.
example : IsSuperstring ([] : List ℕ) [[]] ∧ 0 ≤ 4 * optLength [([] : List ℕ)] :=
  greedy_le_four_opt _ (by decide) (by decide) (by simp [SubstringFree]) _ (.single [])

end CSLibExtTest.Biology.ComputationalBiology.ShortestSuperstringGreedy
