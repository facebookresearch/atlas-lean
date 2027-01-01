/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.CutCount

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

private def edge : Dart := ⟨0, 0, 1⟩

private def pair : Finset Dart := {edge, edge.rev}

example (p : Dart → ℚ) (h : ∀ e ∈ pair, p e.rev = -p e) :
    ∃ f g, ∀ e ∈ pair, current 0 f g e = p e := by
  refine (current_count (U := {1}) (A := ∅) (B := pair) (F := 0) ?_ ?_).2
    (by decide) p h
  · intro e he
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [pair, Dart.rev_rev]
  · intro f g hf hg hz
    have hg' : g = 0 := funext fun x => hg x (by simp)
    subst g
    refine ⟨funext fun x => ?_, rfl⟩
    by_cases h : x = 1
    · subst x
      simpa [current, rise, jump, edge, hf 0 (by simp)] using hz edge (by simp [pair])
    exact hf x (by simpa using h)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
