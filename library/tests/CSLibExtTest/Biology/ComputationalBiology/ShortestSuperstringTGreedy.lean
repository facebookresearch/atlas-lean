/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringTGreedy
-- Reuse the inputs and the runs of MGREEDY of the tests of MGREEDY's bound.
import all CSLibExtTest.Biology.ComputationalBiology.ShortestSuperstringMGreedy

/-!
# Tests for TGREEDY's 3-approximation

* From `abc, bca, xyx`, MGREEDY ends with the finished list `xyx, abca` (a run from the tests of
  MGREEDY), and GREEDY merges these two strings, which do not overlap, into `xyxabca`.
  `tgreedy_le_three_opt` applies to this run, and the bound of `tgreedy_le_three_opt_of_nodup`
  gives `OPT ≥ 3` for that list.
* The hypothesis that `S` has no repetition cannot be dropped: from five copies of `[0]`, a
  nonempty substring-free list, MGREEDY can finish `[0]`, `[0, 0]` and `[0, 0]`, and GREEDY then
  outputs `[0, 0, 0, 0]`, of length `4`, while a shortest common superstring has length `1`.
* `tgreedy_le_three_opt_of_nodup` also applies to the empty list, where GREEDY has no result.
-/

namespace CSLibExtTest.Biology.ComputationalBiology.ShortestSuperstringTGreedy

open WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted
open CSLibExtTest.Biology.ComputationalBiology.ShortestSuperstringMGreedy

/-- GREEDY on `xyx, abca`: neither string overlaps the other, and merging `xyx` with `abca` gives
`xyxabca`. -/
theorem greedyReaches_xyx_abca :
    GreedyReaches ["xyx".toList, "abca".toList] "xyxabca".toList :=
  .step _ 0 1 (by decide) (by decide) _ <|
    show GreedyReaches ["xyxabca".toList] _ from .single _

/-- The theorem applies to this run of TGREEDY on `abc, bca, xyx`. -/
example : IsSuperstring "xyxabca".toList threeWords ∧
    "xyxabca".toList.length ≤ 3 * optLength threeWords :=
  tgreedy_le_three_opt threeWords (by decide) (by decide) substringFree_threeWords _
    mgreedyReaches_threeWords _ greedyReaches_xyx_abca

/-- The output `xyxabca` has length `7`, so the bound `7 ≤ 3 OPT` of the general theorem forces
`OPT ≥ 3`. -/
example : 3 ≤ optLength threeWords := by
  have h := (tgreedy_le_three_opt_of_nodup threeWords (by decide) substringFree_threeWords _
    mgreedyReaches_threeWords _ greedyReaches_xyx_abca).2
  have h7 : "xyxabca".toList.length = 7 := by decide
  omega

/-- GREEDY on the finished list `[0], [0, 0], [0, 0]` of a run of MGREEDY from five copies of
`[0]`: it merges the two copies of `[0, 0]`, of overlap `1`, into `[0, 0, 0]`, and then
`[0, 0, 0]` with `[0]`, of overlap `0`, into `[0, 0, 0, 0]`. -/
theorem greedyReaches_zeros : GreedyReaches [[0], [0, 0], [0, 0]] [0, 0, 0, 0] :=
  .step _ 1 2 (by decide) (by decide) _ <|
    show GreedyReaches [[0, 0, 0], [0]] _ from
    .step _ 0 1 (by decide) (by decide) _ <|
    show GreedyReaches [[0, 0, 0, 0]] _ from .single _

/-- Without `S.Nodup` the conclusion fails: for five copies of `[0]`, nonempty and substring-free,
TGREEDY can output a string of length `4 > 3 OPT`. -/
example : ∃ (S T : List (List ℕ)) (r : List ℕ), S ≠ [] ∧ SubstringFree S ∧
    MGreedyReaches S [] T ∧ GreedyReaches T r ∧ ¬ r.length ≤ 3 * optLength S :=
  ⟨zeros, _, _, by decide, substringFree_zeros, mgreedyReaches_zeros, greedyReaches_zeros, by
    rw [optLength_zeros]
    decide⟩

/-- The general theorem applies to the empty list, which the wanted statement excludes; it holds
there vacuously, as GREEDY has no result on an empty list. -/
example (r : List ℕ) (hr : GreedyReaches [] r) :
    IsSuperstring r [] ∧ r.length ≤ 3 * optLength ([] : List (List ℕ)) :=
  tgreedy_le_three_opt_of_nodup [] List.nodup_nil (fun _ hs => absurd hs List.not_mem_nil) []
    (.done []) r hr

end CSLibExtTest.Biology.ComputationalBiology.ShortestSuperstringTGreedy
