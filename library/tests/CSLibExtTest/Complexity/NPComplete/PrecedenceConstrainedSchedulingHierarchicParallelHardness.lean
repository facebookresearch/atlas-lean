/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallelHardness

/-!
# Tests for the reduction from SAT to PRECEDENCE CONSTRAINED SCHEDULING for hierarchic parallel
graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallelHardness

open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingFeasible)

-- The test of the instance accepts three distinct elements below `3q` and at least `q` sets.
example : okb (1, [[0, 1, 2]]) = true := by decide

example : okb (2, [[0, 1, 2], [3, 4, 5], [0, 3, 4]]) = true := by decide

-- It rejects a repeated element, an element of at least `3q`, a set of two elements, and fewer
-- than `q` sets.
example : okb (1, [[0, 0, 2]]) = false := by decide

example : okb (1, [[0, 1, 3]]) = false := by decide

example : okb (1, [[0, 1]]) = false := by decide

example : okb (2, [[0, 1, 2]]) = false := by decide

-- A malformed instance goes to the instance with no processors, which is a no-instance.
example : reduceInst (1, [[0, 1]]) = ([], 0, [], 0) := by decide

example : precedenceConstrainedSchedulingHierarchicParallelDec
    (MetaMathlibExt.BitstringEncoding.bitEncode (reduceInst (1, [[0, 1]]))) = false := by
  rw [show reduceInst (1, [[0, 1]]) = junk by decide]
  simp [precedenceConstrainedSchedulingHierarchicParallelDec,
    MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, junk_not_wellFormed]

-- With `q = 1` and one set: the branches run in slots `1` to `10`, on 7 processors, with 64
-- tasks in all.
example : T (1, [[0, 1, 2]]) = 10 ∧ mP (1, [[0, 1, 2]]) = 7 := by decide

example : (labels (1, [[0, 1, 2]])).length = 64 := by decide

-- The instance of a well-formed source is well formed, and its order is that of a hierarchic
-- parallel graph.
example : WellFormed (target (1, [[0, 1, 2]])) := target_wellFormed _

-- The set `{0, 1, 2}` covers the universe `{0, 1, 2}`: the instance has a schedule.
example : PrecedenceConstrainedSchedulingFeasible (target (1, [[0, 1, 2]])) :=
  feasible_of_cover (A := {0}) ⟨by decide, by decide, by decide⟩

-- Nothing covers the element `2`: the instance has no schedule.
example : ¬ PrecedenceConstrainedSchedulingFeasible (target (1, [[0, 1, 3]])) := by
  intro h
  obtain ⟨A, hA1, -, hA3⟩ := cover_of_feasible h
  have h2 := hA3 2 (by decide)
  rw [Finset.card_eq_one] at h2
  obtain ⟨c, hc⟩ := h2
  have hm : c ∈ A.filter fun c => 2 ∈ ([[0, 1, 3]] : List (List ℕ)).getD c [] := by
    rw [hc]
    exact Finset.mem_singleton_self c
  obtain ⟨hcA, hc2⟩ := Finset.mem_filter.mp hm
  have hc0 : c = 0 := by
    have := hA1 c hcA
    simp only [nS, List.length_singleton] at this
    omega
  subst hc0
  simp at hc2

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec precedenceConstrainedSchedulingHierarchicParallelDec :=
  satDec_polyManyOneRed_precedenceConstrainedSchedulingHierarchicParallel

end CSLibExtTest.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallelHardness
