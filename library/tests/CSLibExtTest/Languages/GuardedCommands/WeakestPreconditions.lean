/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.GuardedCommands.WeakestPreconditions

namespace Cslib.Languages.GuardedCommands.WeakestPreconditionsTest

private def testBit (b s : Bool) := b == s
private def write (b : Bool) (_ : Bool) := [b]
private def clear : Arm Bool (Stmt Bool Bool) := ⟨true, .basic false, []⟩
private def keep : Arm Bool (Stmt Bool Bool) := ⟨true, .basic true, []⟩

-- A stuck primitive and a disabled alternative both fail, even for the true postcondition.
example : ¬ wp testBit (fun (_ _ : Bool) => []) [.basic true] (fun _ => True) true := by
  simp [wp_basic]

example : ¬ wp testBit write [.alternative clear []] (fun _ => True) false := by
  simp [wp_alternative, clear, testBit]

-- At zero selections a disabled repetition has already succeeded.
example : wp testBit write [.repetition clear []] (· = false) false := by
  exact wp_repetition.mpr ⟨0, rfl, by simp [clear, testBit]⟩

-- The outer loop needs only one selection even though its body also selects an arm.
example :
    let nested : Arm Bool (Stmt Bool Bool) := ⟨true, .repetition clear [], []⟩
    ¬ loopApprox testBit write nested [] (· = false) 0 true ∧
      loopApprox testBit write nested [] (· = false) 1 true := by
  intro nested
  refine ⟨fun h => Bool.noConfusion h.1, Or.inl (wp_alternative.mpr ⟨⟨nested, by simp, rfl⟩, ?_⟩)⟩
  intro b hb _
  obtain rfl := List.mem_singleton.mp hb
  apply wp_repetition.mpr
  exact ⟨1, Or.inl (by simp [wp_alternative, wp_basic, loopApprox, clear, testBit, write])⟩

-- One enabled choice clears the bit, but another can keep it set forever.
example : ¬ wp testBit write [.repetition clear [keep]] (fun _ => True) true := by
  rw [wp_repetition]
  rintro ⟨k, hk⟩
  have on : ∃ b ∈ [clear, keep], testBit b.guard true = true := ⟨clear, by simp, rfl⟩
  induction k with
  | zero => exact hk.2 on
  | succ k ih =>
    rcases hk with h | stop
    · have same := (wp_alternative.mp h).2 keep (by simp) rfl
      exact ih ((wp_basic.mp same).2 true (by simp [write]))
    · exact stop.2 on

-- A demonic choice can guarantee a disjunction without guaranteeing either disjunct.
example :
    let W := wp testBit write [.alternative clear [keep]]
    W (fun b => b = true ∨ b = false) true ∧ ¬ (W (· = true) true ∨ W (· = false) true) := by
  simp [wp_alternative, wp_basic, clear, keep, testBit, write]

-- A variant compares the end of the whole sequence with its initial state.
example : wdec testBit write [.basic true, .basic false] (fun b => if b then 1 else 0) true := by
  apply (wp_append (S := [.basic true]) (T := [.basic false])).mpr
  simp [wp_basic, write]

end Cslib.Languages.GuardedCommands.WeakestPreconditionsTest
