/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Board

open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

-- A variable can satisfy two equal unit clauses.
example : Nonempty ((board 1 (fun _ _ => some true) 2).Fill
    (assignmentPorts [true]) (assignmentPorts [true])) :=
  (board_drives 1 (fun _ _ => some true) 2).realizes.complete _ _
    ⟨[true], ⟨rfl, fun _ _ => rfl⟩, rfl, rfl⟩

-- Opposite unit clauses cannot be matched, since the sole variable persists.
example {s : MetaMathlibExt.Complexity.NPComplete.Tatamibari.Slots} {r x : ℕ} :
    ¬(board 1 (fun i _ => some (i == 0)) 2).Matches s r x := by
  intro h
  obtain ⟨_, _, ⟨v, ⟨hv, hv'⟩, _, _⟩, _, _⟩ :=
    (board_drives 1 (fun i _ => some (i == 0)) 2).realizes.sound _ _ _ h
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hv
  have h₁ := hv' 0 (by decide)
  have h₂ := hv' 1 (by decide)
  cases b
  · exact Bool.false_ne_true h₁
  · exact Bool.false_ne_true h₂
