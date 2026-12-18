/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingFirstUnluckyRun
import MathlibExt.Combinatorics.Enumerative.StirlingLuckySetComputation

/-! # Tests for the preference of the second lucky car -/

open MetaMathlibExt

private def shortWord : Fin 4 → ℕ := ![1, 2, 2, 1]
private def longWord : Fin 6 → ℕ := ![1, 1, 3, 3, 2, 2]

private theorem shortStirling : IsStirlingPermutation 2 shortWord := by
  apply IsStirlingPermutation.of_count_ofFn (by decide)
  · intro v hv
    obtain h | h : v = 1 ∨ v = 2 := by have := Finset.mem_Icc.mp hv; omega
    all_goals subst v; decide
  · decide

private theorem longStirling : IsStirlingPermutation 3 longWord := by
  apply IsStirlingPermutation.of_count_ofFn (by decide)
  · intro v hv
    obtain h | h | h : v = 1 ∨ v = 2 ∨ v = 3 := by have := Finset.mem_Icc.mp hv; omega
    all_goals subst v; decide
  · decide

-- In 1221 the first two cars are lucky, and both bounds on the second preference are tight.
private theorem shortRank : 2 ∈ stirlingLuckySet (n := 2) shortWord ∧
    ((stirlingLuckySet (n := 2) shortWord).filter (· < 2)).card = 1 := by
  rw [show stirlingLuckySet (n := 2) shortWord = {1, 2} from stirlingLuckySet_small.2]
  decide

example : IsStirlingPermutation 2 shortWord ∧ shortWord 0 = 1 ∧
    2 ∈ stirlingLuckySet (n := 2) shortWord ∧
    ((stirlingLuckySet (n := 2) shortWord).filter (· < 2)).card = 1 ∧
    2 ≤ shortWord 1 ∧ shortWord 1 ≤ 2 :=
  ⟨shortStirling, by decide, shortRank.1, shortRank.2, by decide, by decide⟩

-- In 113322 the parking assignment is 123456: car 2 is displaced and car 3 gets spot 3.
-- Certify the assignment and compute the lucky set without the theorem under test.
example : stirlingLuckySet (n := 3) longWord = {1, 3} ∧ longWord 0 = 1 ∧
    3 ≤ longWord 2 ∧ longWord 2 ≤ 3 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  exact (stirlingLuckySet_of_greedy_assignment longStirling (fun i => i) {1, 3}
    (by decide) (by decide)).1

example : 2 ≤ shortWord 1 ∧ shortWord 1 ≤ 2 :=
  stirling_second_lucky_pref 2 shortWord shortStirling 2 shortRank.1 shortRank.2
    1 (by decide) (by decide)
