/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringGreedyDefs
import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringMGreedy

/-!
# Tests for MGREEDY's 4-approximation

* From `abc, bca, xyx`, MGREEDY merges `abc` and `bca` and then finishes `abca` and `xyx`;
  `mgreedy_le_four_opt` applies to this run, and its bound gives `OPT ≥ 2` for that list.
* The hypothesis that `S` has no repetition cannot be dropped: from five copies of `[0]`, a
  nonempty substring-free list, MGREEDY can finish `[0, 0]`, `[0, 0]` and `[0]`, of total length
  `5`, while a shortest common superstring has length `1`.
* `mgreedy_le_four_opt_of_nodup` also covers the empty list.
-/

namespace CSLibExtTest.Biology.ComputationalBiology.ShortestSuperstringMGreedy

open WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted

/-- The input `abc, bca, xyx`. -/
public abbrev threeWords : List (List Char) := ["abc".toList, "bca".toList, "xyx".toList]

/-- A run of MGREEDY from `abc, bca, xyx` that ends with the finished list `xyx, abca`. -/
public theorem mgreedyReaches_threeWords :
    MGreedyReaches threeWords [] ["xyx".toList, "abca".toList] :=
  .mergeStep _ _ 0 1 (by decide) (by decide) _ <|
    show MGreedyReaches ["abca".toList, "xyx".toList] [] _ from
    .finish _ _ 0 (by decide) _ <|
    show MGreedyReaches ["xyx".toList] ["abca".toList] _ from
    .finish _ _ 0 (by decide) _ (.done _)

/-- `abc, bca, xyx` is substring-free. -/
public theorem substringFree_threeWords : SubstringFree threeWords := by
  unfold SubstringFree
  decide

/-- The theorem applies to this run, for both orders of the finished strings. -/
example (T' : List (List Char)) (hT' : T'.Perm ["xyx".toList, "abca".toList]) :
    IsSuperstring T'.flatten threeWords ∧ T'.flatten.length ≤ 4 * optLength threeWords :=
  mgreedy_le_four_opt threeWords (by decide) (by decide) substringFree_threeWords _
    mgreedyReaches_threeWords T' hT'

/-- The output `abcaxyx` has length `7`, so the bound `7 ≤ 4 OPT` forces `OPT ≥ 2`. -/
example : 2 ≤ optLength threeWords := by
  have h := (mgreedy_le_four_opt threeWords (by decide) (by decide) substringFree_threeWords _
    mgreedyReaches_threeWords ["abca".toList, "xyx".toList] (.swap _ _ _)).2
  have h7 : (["abca".toList, "xyx".toList] : List (List Char)).flatten.length = 7 := by decide
  omega

/-- Five copies of `[0]`: a nonempty list with repetition. -/
public abbrev zeros : List (List ℕ) := [[0], [0], [0], [0], [0]]

/-- Five copies of `[0]` are substring-free: no string is a substring of a different one. -/
public theorem substringFree_zeros : SubstringFree zeros := by
  unfold SubstringFree
  decide

/-- A shortest common superstring of copies of `[0]` has length `1`. -/
public theorem optLength_zeros : optLength zeros = 1 := by
  have hx0 : IsSuperstring [0] zeros := by
    unfold IsSuperstring
    decide
  unfold optLength
  apply le_antisymm
  · exact Nat.sInf_le ⟨[0], hx0, rfl⟩
  · obtain ⟨x, hx, hlen⟩ := Nat.sInf_mem (⟨1, [0], hx0, rfl⟩ :
      ({n | ∃ x, IsSuperstring x zeros ∧ x.length = n} : Set ℕ).Nonempty)
    rw [← hlen]
    exact (hx [0] (by decide)).length_le

/-- A run of MGREEDY from five copies of `[0]`: it merges two copies into `[0, 0]`, whose
self-overlap `1` then forces it to be finished, twice, and finishes the last `[0]`. -/
public theorem mgreedyReaches_zeros : MGreedyReaches zeros [] [[0], [0, 0], [0, 0]] :=
  .mergeStep _ _ 0 1 (by decide) (by decide) _ <|
    show MGreedyReaches [[0, 0], [0], [0], [0]] [] _ from
    .finish _ _ 0 (by decide) _ <|
    show MGreedyReaches [[0], [0], [0]] [[0, 0]] _ from
    .mergeStep _ _ 0 1 (by decide) (by decide) _ <|
    show MGreedyReaches [[0, 0], [0]] [[0, 0]] _ from
    .finish _ _ 0 (by decide) _ <|
    show MGreedyReaches [[0]] [[0, 0], [0, 0]] _ from
    .finish _ _ 0 (by decide) _ (.done _)

/-- Without `S.Nodup` the conclusion fails: for five copies of `[0]`, nonempty and substring-free,
MGREEDY can output a string of length `5 > 4 OPT`. -/
example : ∃ S T : List (List ℕ), S ≠ [] ∧ SubstringFree S ∧ MGreedyReaches S [] T ∧
    ¬ T.flatten.length ≤ 4 * optLength S :=
  ⟨zeros, _, by decide, substringFree_zeros, mgreedyReaches_zeros, by
    rw [optLength_zeros]
    decide⟩

/-- The general theorem covers the empty list, where the only run finishes nothing. -/
example : IsSuperstring ([] : List (List ℕ)).flatten [] ∧
    ([] : List (List ℕ)).flatten.length ≤ 4 * optLength ([] : List (List ℕ)) :=
  mgreedy_le_four_opt_of_nodup [] List.nodup_nil (fun _ hs => absurd hs List.not_mem_nil) []
    (.done []) [] (List.Perm.refl [])

end CSLibExtTest.Biology.ComputationalBiology.ShortestSuperstringMGreedy
