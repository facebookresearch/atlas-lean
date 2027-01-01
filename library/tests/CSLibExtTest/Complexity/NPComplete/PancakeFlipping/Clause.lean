/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Clause

/-!
# Three possible tests in a clause

For three occurrences of a negative literal, the first calls require that
the negative polarity be unlocked.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

private def row : Row := ⟨0, (0, false), (0, false), (0, false)⟩

example : Rows.Satisfied [row] (fun l => !l.2) := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨none, rfl⟩

example {f : Signal → List ℕ} (h : Rows.Played Prod.snd [row] f) : False := by
  obtain ⟨(_ | b), hb⟩ := h.satisfied row (by simp)
  · contradiction
  · cases b <;> contradiction
