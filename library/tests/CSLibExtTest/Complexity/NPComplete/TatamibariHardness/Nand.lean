/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Nand

open MetaMathlibExt.Complexity.NPComplete.Tatamibari
open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

example : nand.width = 19 ∧ nand.height = 3 := ⟨rfl, rfl⟩

example (a b : Bool) : Nonempty (nand.Fill (nandInputs a b) (nandOutput (!(a && b)))) :=
  nand_realizes.complete _ _ ⟨a, b, rfl, rfl⟩

example : Nonempty (nand.Fill (nandInputs true true) (nandOutput false)) :=
  nand_realizes.complete _ _ ⟨true, true, rfl, rfl⟩

example : Nonempty (nand.Fill (nandInputs false true) (nandOutput true)) :=
  nand_realizes.complete _ _ ⟨false, true, rfl, rfl⟩

example {s : Slots} {r x : ℕ} (h : nand.Matches s r x) :
    ∃ a b : Bool, s.Signal r (x + 142) a ∧ s.Signal r (x + 350) b ∧
      s.Signal (r + 53) (x + 246) (a && b) := by
  obtain ⟨_, _, ⟨a, b, rfl, rfl⟩, u, v⟩ := nand_realizes.sound s r x h
  refine ⟨a, b, ?_, ?_, ?_⟩
  · simpa using u 5 (by simp [nandInputs, padContacts]) a rfl
  · simpa using u 13 (by simp [nandInputs, padContacts]) b rfl
  · have he : r + 18 * nand.height - 1 = r + 53 := by rw [show nand.height = 3 from rfl]; omega
    simpa [he] using v 9 (by simp [nandOutput, padContacts]) (!(a && b)) rfl
