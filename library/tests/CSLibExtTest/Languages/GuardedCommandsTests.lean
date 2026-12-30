/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.GuardedCommands

namespace Cslib.Languages.GuardedCommands.Tests

-- A guard tests the current bit, and a basic statement writes a bit.
private def bits := guardedCommands Bool Bool Bool (fun b s => b == s) (fun b _ s' => s' = b)

private def keep : Arm Bool (Stmt Bool Bool) := ⟨true, .basic true, []⟩
private def clear : Arm Bool (Stmt Bool Bool) := ⟨true, .basic true, [.basic false]⟩

-- Either enabled arm may run, including the one listed second.
example : bits.step (.run [.alternative keep [clear]] true) (.run [.basic true] true) ∧
    bits.step (.run [.alternative keep [clear]] true) (.run [.basic true, .basic false] true) := by
  constructor
  · exact Or.inr ⟨keep, by simp, rfl, rfl⟩
  · exact Or.inr ⟨clear, by simp, rfl, rfl⟩

-- With no enabled arm, only the repetition may continue.
example (target : Config Bool Bool Bool) :
    bits.step (.run [.alternative clear [], .basic true] false) target ↔ target = .abort := by
  simp [bits, guardedCommands, Step, clear]

example (target : Config Bool Bool Bool) :
    bits.step (.run [.repetition clear [], .basic true] false) target ↔
      target = .run [.basic true] false := by
  simp [bits, guardedCommands, Step, clear]

-- The two writes execute in order, then the repetition tests the new bit and exits.
example : Relation.ReflTransGen bits.step (.run [.repetition clear []] true) (.done false) := by
  refine .head (b := .run [.basic true, .basic false, .repetition clear []] true)
    (Or.inr ⟨clear, by simp, rfl, rfl⟩) ?_
  refine .head (b := .run [.basic false, .repetition clear []] true) ⟨true, rfl, rfl⟩ ?_
  refine .head (b := .run [.repetition clear []] false) ⟨false, rfl, rfl⟩ ?_
  refine .head (b := .run [] false) (Or.inl ⟨rfl, by simp [clear]⟩) ?_
  exact .single rfl

-- The same loop cannot terminate with the bit still set, regardless of its initial value.
example (s : Bool) : ¬ Relation.ReflTransGen bits.step (.run [.repetition clear []] s)
    (.done true) := by
  intro run
  have off := bits.proper_repetition_termination clear [] s true run clear (by simp)
  contradiction

end Cslib.Languages.GuardedCommands.Tests
