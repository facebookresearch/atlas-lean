/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ChoiceBlocks
meta import CSLibExt.Complexity.ChoiceBlocks

/-! # Data-dependent phase boundaries and a verifier that needs a deterministic suffix -/

open Cslib.Complexity.ChoiceBlocks

private def paths : ℕ → View ℕ
  | 0 => .fork true 1 2
  | 1 => .fork false 3 4
  | 2 => .fork true 1 3
  | 3 => .stop true
  | _ => .stop false

#guard outcome paths true 3 0 == (true,2)
#guard outcome paths false 3 0 == (true,3)
-- The first row uses one bit on the left route but two on the right route.
#guard replay paths 2 3 true 0 (fun _ _ => false) == (true,2)
#guard replay paths 2 3 true 0 (fun i _ => i == 1) == (false,2)
#guard replay paths 2 3 true 0 (fun _ _ => true) == (true,2)
#guard audit paths 2 3 true 0 (fun _ _ => false) == (true,5)
#guard replay paths 2 1 true 0 (fun _ _ => true) == (false,1)

-- Two single-bit rows test equality. A separate deterministic transition is required before
-- halting, and must not introduce an alternation after the last row.
private abbrev S := List Bool × Bool
private def feed (s : S) (b : Bool) : S := (b::s.1,false)
private def verify (s : S) : Bool ⊕ S := if s.2 then
    .inl (match s.1 with | [a,b] => a == b | _ => false) else .inr (s.1,true)
#guard fromVerifier 0 feed verify 2 1 false ([],false) == (true,2)
#guard fromVerifier 0 feed verify 2 1 true ([],false) == (false,2)
#guard fromVerifier 0 feed verify 2 0 false ([],false) == (false,2)
#guard testTable feed verify 1 (fun _ : Fin 2 => fun _ : Fin 1 => false) ([],false)

-- The public characterization lemmas compute these values at the proof level.
example : outcome paths true 0 3 = (true,0) := outcome_stop paths true 0 rfl
example : outcome paths true 0 0 = (false,0) := outcome_fork_zero paths true rfl
example : (outcome paths true 1 1).1 = false := by
  rw [outcome_fork_succ paths true 0 rfl, outcome_stop paths false 0 (c := 3) rfl,
    outcome_stop paths false 0 (c := 4) rfl]; rfl
example : quantified 1 1 true (fun ws => ws 0 0 = true) := by
  rw [quantified_succ_true]; exact ⟨fun _ => true, (quantified_zero ..).mpr rfl⟩
example : testTable feed verify 0 (fun _ : Fin 0 => fun _ : Fin 1 => false) ([],false) = false :=
  testTable_timeout feed verify _ rfl
