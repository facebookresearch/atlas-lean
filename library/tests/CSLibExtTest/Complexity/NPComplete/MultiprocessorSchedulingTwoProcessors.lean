/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors
import Mathlib.Tactic.FinCases

/-! # MULTIPROCESSOR SCHEDULING with two processors belongs to NP: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors

-- The theorem, in the form stated for the problem.
example : multiprocessorSchedulingTwoProcessorsDec ∈ Cslib.Complexity.NP :=
  multiprocessorSchedulingTwoProcessors_mem_NP

-- Two tasks of length `1` on two processors meet the deadline `1`: both start at time `0`.
example :
    WellFormed ([1, 1], 2, 1) ∧ MultiprocessorSchedulingTwoProcessorsFeasible ([1, 1], 2, 1) :=
  ⟨⟨⟨by simp, by decide, by decide⟩, rfl⟩,
    ⟨fun _ => 0, fun u => (Finset.card_filter_le _ _).trans (by simp), fun t => by
      fin_cases t <;> rfl⟩⟩

-- An instance with three processors is not a two-processor instance.
example : ¬ WellFormed ([1, 1], 3, 1) := fun h => absurd h.2 (by decide)

#print axioms multiprocessorSchedulingTwoProcessors_mem_NP

end
