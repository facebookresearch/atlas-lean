/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DecisionTreeThreePositivesHardness

/-!
# Tests for the reduction to decision trees with at most three positives
-/

namespace MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec decisionTreeThreePositivesDec :=
  satDec_polyManyOneRed_decisionTreeThreePositives

-- The empty cover leaves the four extra objects and a balanced tree of cost eight.
example : (reduce (0, [])).2.2 = 8 ∧ DecisionTree.DecisionTreeFeasible (reduce (0, [])) := by
  refine ⟨by decide, ((reduce_correct _).mp ⟨((valid_iff _).mp (by decide)).2, ?_⟩).2⟩
  exact ⟨[], List.Sublist.refl _, by simp⟩

-- A repeated triple does not prevent choosing the two disjoint triples.
example : let i : Input := (2, [[0, 1, 2], [0, 1, 2], [3, 4, 5]])
    (reduce i).2.2 = 35 ∧ DecisionTree.DecisionTreeFeasible (reduce i) := by
  intro i
  refine ⟨by decide, ((reduce_correct i).mp ⟨((valid_iff i).mp (by decide)).2, ?_⟩).2⟩
  refine ⟨i.2, List.Sublist.refl _, ?_⟩
  intro x hx
  change x < 6 at hx
  by_cases h : x < 3
  · refine ⟨[0, 1, 2], by simp [i]; omega, ?_⟩
    simp [i]; omega
  · refine ⟨[3, 4, 5], by simp [i]; omega, ?_⟩
    simp [i]; omega

-- The same bound cannot be attained if two forced triples overlap.
example : ¬ DecisionTree.DecisionTreeFeasible (reduce (2, [[0, 1, 2], [2, 3, 4], [0, 4, 5]])) := by
  let i : Input := (2, [[0, 1, 2], [2, 3, 4], [0, 4, 5]])
  have hv : valid i := by decide
  intro ht
  have hw : WellFormed (reduce i) := by
    simp only [reduce, hv, ite_true]
    exact target_wellFormed ((valid_iff i).mp hv).2
  obtain ⟨C, hC, hcov⟩ := ((reduce_correct i).mpr ⟨hw, ht⟩).2
  obtain ⟨s, ⟨hs, h1⟩, _⟩ := hcov 1 (by decide)
  obtain ⟨t, ⟨ht', h3⟩, _⟩ := hcov 3 (by decide)
  have hs' := hC.subset hs
  have ht'' := hC.subset ht'
  simp [i] at hs' ht''
  have es : s = [0, 1, 2] := by grind
  have et : t = [2, 3, 4] := by grind
  subst s t
  exact absurd ((hcov 2 (by decide)).unique ⟨hs, by decide⟩ ⟨ht', by decide⟩) (by decide)

-- Oversized universes, repeated elements, and out-of-range elements all trigger rejection.
example : reduce (1000000, []) = reject ∧ reduce (1, [[0, 1]]) = reject ∧
    reduce (1, [[0, 1, 1]]) = reject ∧ reduce (1, [[0, 1, 3]]) = reject := by decide

end MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives
