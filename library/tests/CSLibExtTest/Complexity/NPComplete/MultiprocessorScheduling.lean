/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorScheduling
import Mathlib.Tactic.FinCases

/-! # MULTIPROCESSOR SCHEDULING belongs to NP: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling

-- The theorem, in the form stated for the problem.
example : multiprocessorSchedulingDec ∈ Cslib.Complexity.NP :=
  multiprocessorScheduling_mem_NP

-- Two tasks of length `1` on two processors meet the deadline `1`: both start at time `0`.
example : MultiprocessorSchedulingFeasible ([1, 1], 2, 1) :=
  ⟨fun _ => 0, fun u => (Finset.card_filter_le _ _).trans (by simp), fun t => by
    fin_cases t <;> rfl⟩

-- On one processor they do not: one of them starts at time `1` or later, or both run at once.
example : ¬ MultiprocessorSchedulingFeasible ([1, 1], 1, 1) := by
  rintro ⟨σ, hrun, hend⟩
  have h0 := hend 0
  have h1 := hend 1
  have hσ0 : σ 0 = 0 := by simp [taskLength] at h0; omega
  have hσ1 : σ 1 = 0 := by simp [taskLength] at h1; omega
  have hall : running ([1, 1], 1, 1) σ 0 = Finset.univ := by
    ext x
    fin_cases x <;> simp [running, taskLength, hσ0, hσ1]
  have := hrun 0
  rw [hall] at this
  simp at this

#print axioms multiprocessorScheduling_mem_NP

end
