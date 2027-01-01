/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessorsSatDecPolyManyOneRedConcurrentTaskSchedulingThreeProcessors

/-!
# Tests for the reduction from SAT to CONCURRENT TASK SCHEDULING ON THREE PROCESSORS
-/

namespace CSLibExtTest.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessorsSatDec

open MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceFeasible)

-- One task, one processor, deadline one: a chain over one phase step (degree `2`) and one gap
-- step (degree `1`), the task (degree `1`) and the task after it (degree `2`).
example : toCTS ([1], 1, [], 1) = ((3, 1, [3], [[2], [1], [1], [2]], 2), [(0, 1), (2, 3)]) := by
  decide

-- The number of processors and the deadline are capped at the number of tasks.
example : toCTS ([1], 5, [], 7) = toCTS ([1], 1, [], 1) := by decide

-- An instance with no processors has a malformed or infeasible image.
example : ¬ (WellFormed (toCTS ([1], 0, [], 1)) ∧ PrecedenceFeasible (toCTS ([1], 0, [], 1))) :=
  fun h => absurd ((toCTS_iff (Or.inl rfl)).1 h).1.2.1 (lt_irrefl 0)

-- Two tasks in series on one processor do not fit in one slot.
example : ¬ PrecedenceFeasible (toCTS ([1, 1], 1, [(0, 1)], 1)) := by
  intro h
  obtain ⟨τ, hd, -, hprec⟩ := slots_of_feasN ((feasible_build_iff _ _ _ _).1 h)
  have h1 := hprec 0 1 (by decide) (by decide) (by decide)
  have h2 : τ 1 < 1 := hd 1 (by decide)
  omega

-- They fit in two slots, one in each.
example : PrecedenceFeasible (toCTS ([1, 1], 1, [(0, 1)], 2)) := by
  refine (feasible_build_iff _ _ _ _).2 (feasN_of_slots (fun t => t) (fun t ht => ?_)
    (fun k => ?_) (fun t t' _ _ h => ?_))
  · change t < 2
    exact ht
  · refine (Finset.card_le_one.2 fun a ha b hb => ?_).trans (by decide)
    simp only [Finset.mem_filter] at ha hb
    omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    omega

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec concurrentTaskSchedulingThreeProcessorsDec :=
  satDec_polyManyOneRed_concurrentTaskSchedulingThreeProcessors

end CSLibExtTest.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessorsSatDec
