/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.EmptyTapeOutput

namespace CSLibExtTest.Computability.Decidability.EmptyTapeOutput

open Cslib.Decidability
open Nat.Partrec (Code)
open Encodable Denumerable

private noncomputable def blank (e : ℕ) := (ofNat Code e).eval 0

example : encode (Code.const 1) ∈ emptyTapeOutput blank 1 ∧
    encode (Code.const 0) ∈ emptyTapeOutput blank 0 := by
  simp [emptyTapeOutput, blank, ofNat_encode, Code.eval_const]

-- A third output is a halting computation in neither designated set.
example : encode (Code.const 2) ∈ emptyTapeOutput blank 2 ∧
    encode (Code.const 2) ∉ emptyTapeOutput blank 1 ∪ emptyTapeOutput blank 0 := by
  simp [emptyTapeOutput, blank, ofNat_encode, Code.eval_const]

-- A search for a zero of the constant one function never returns any value.
example : encode (Code.rfind' (Code.const 1)) ∉ ⋃ b, emptyTapeOutput blank b := by
  unfold blank
  rw [iUnion_emptyTapeOutput_eq_haltingSet]
  simp [haltingSet, ofNat_encode, Code.eval, Nat.unpaired, Code.eval_const]
  intro h
  obtain ⟨_, hn, _⟩ := Nat.rfind_dom.mp h
  exact Bool.false_ne_true (Part.mem_some_iff.mp hn).symm

-- Deciding the one-output set would give a separator by taking the set itself.
example : ¬ TM2Decidable (· ∈ emptyTapeOutput blank 1) := by
  intro h
  obtain ⟨hd, hn⟩ := recursivelyInseparable_code_eval_zero
  exact hn (emptyTapeOutput blank 1) h Set.Subset.rfl hd.symm

end CSLibExtTest.Computability.Decidability.EmptyTapeOutput
