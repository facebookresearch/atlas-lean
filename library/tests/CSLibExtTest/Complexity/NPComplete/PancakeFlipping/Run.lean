/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Run

/-!
# Assignments and contradictory unit clauses

Repeating the same literal three times demands a single bit. A program
with one column and two such rows at opposite signs cannot win under
any suffix.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

private def unitRow (b : ℕ) (p : Bool) : Row := ⟨b, (0, p), (0, p), (0, p)⟩

example (s : List ℕ) :
    ¬ Wins (program [⟨0, 0⟩] [unitRow 57 false, unitRow 207 true] ++ s) := by
  intro hw
  obtain ⟨a, ha⟩ := read_assignment (by simp [Columns.labels]) (by
    intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rcases i with _ | (_ | _) <;>
      simp [unitRow, Columns.labels, Row.selected]) hw
  have hz (p : Bool) (b : ℕ) (h : unitRow b p ∈ [unitRow 57 false, unitRow 207 true]) :
      p = a 0 := by
    obtain ⟨(_ | (_ | _)), hv⟩ := ha _ h <;> simpa [truth, Row.selected, unitRow] using hv
  have hf := hz false 57 (by simp)
  have ht := hz true 207 (by simp)
  simp [← hf] at ht
