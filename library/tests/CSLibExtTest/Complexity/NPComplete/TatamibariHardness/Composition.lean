/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Composition

open MetaMathlibExt.Complexity.NPComplete.Tatamibari

-- A single vertical track between two margins. The top and bottom are free.
private def strip (x : ℕ) : Stamp :=
  if x = 1 then .bar false false true true false else .margin

example {i : TatamibariInstance} (l : Layout i 2 3 (fun _ x => (strip x).shape)) :
    TatamibariFeasible i := by
  have p : Painting 2 3 (fun _ x => (strip x).shape) := {
    tile := fun _ => strip
    shape := fun _ _ _ _ => rfl
    horizontal := by
      intro a ha b hb
      rcases show b = 0 ∨ b = 1 by omega with rfl | rfl <;> rfl
    vertical := by
      intro a ha b hb
      rcases show b = 0 ∨ b = 1 ∨ b = 2 by omega with rfl | rfl | rfl <;> rfl
    margins := fun _ _ => ⟨rfl, rfl⟩
  }
  exact p.feasible l

-- The two sides of a horizontal join name the same marked column.
example {i : TatamibariInstance} {g : ℕ → ℕ → Shape} (l : Layout i 1 3 g) :
    Marked i 17 26 := by
  exact (l.marks 0 (by decide) 1 (by decide) 17 (by decide) 0 (by decide)).mpr
    ⟨[], _, rfl, rfl⟩
