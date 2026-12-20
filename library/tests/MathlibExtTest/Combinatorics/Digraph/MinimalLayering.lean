/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.MinimalLayering
import Mathlib.Tactic.FinCases

/-! # Feasible versus tight layers -/

namespace MinimalLayeringTest

private def merge : Digraph (Fin 3) := ⟨fun u v => u < 2 ∧ v = 2⟩

private def level (v : Fin 3) : ℕ := if v = 2 then 1 else 0

private theorem level_tight : merge.IsTightLayering level := by
  constructor
  · intro u v e
    obtain ⟨h, rfl⟩ := e
    have hu : u ≠ 2 := Fin.ne_of_lt h
    simp [level, hu]
  · intro v
    by_cases hv : v = 2
    · exact Or.inr ⟨0, by simp [merge, hv], by simp [level, hv]⟩
    · exact Or.inl (by simp [level, hv])

-- A loose schedule can delay the shared successor by more than one layer.
example : ¬ merge.IsTightLayering (fun v => 2 * level v) := by
  rintro ⟨_, h⟩
  obtain h | ⟨u, _, h⟩ := h 2
  · simp [level] at h
  · by_cases hu : u = 2 <;> simp [level, hu] at h

-- The two incomparable sources receive the same layer in every tight schedule.
example {f} (h : merge.IsTightLayering f) : f 0 = f 1 := by
  have e : f = level := le_antisymm (h.le level_tight.1) (level_tight.le h.1)
  simp [e, level]

example (G : Digraph Empty) : ∃! f : Empty → ℕ, G.IsTightLayering f :=
  Digraph.IsAcyclic.existsUnique_tightLayering (fun v => v.elim)

end MinimalLayeringTest
