/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.BusyBeaverDominance

open Cslib.BusyBeaver Turing

-- On empty input the writer still needs its turnaround state. A stationary write
-- must leave the newly written bit under the head for the halting test.
example : 1 ≤ busyBeaverOnes 3 := by
  let M : TM0.Machine Bool Unit := fun _ b ↦ if b then none else some ((), .write true)
  have h : ListBlank.mk [true] ∈ TM0.eval M [] := by
    refine (Part.mem_map_iff _).mpr ⟨⟨(), (Tape.mk₁ []).write true⟩, ?_, rfl⟩
    exact StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.single rfl, rfl⟩
  simpa using count_true_le_busyBeaverOnes M [] h

-- Immediate halt: count bits on both sides of an internal zero, not just the first run.
example : 2 ≤ busyBeaverOnes 6 := by
  let M : TM0.Machine Bool Unit := fun _ _ ↦ none
  have h : ListBlank.mk [true, false, true] ∈ TM0.eval M [true, false, true] := by
    refine (Part.mem_map_iff _).mpr ⟨_, StateTransition.mem_eval.mpr ⟨.refl, rfl⟩, ?_⟩
    exact Tape.mk'_right₀ _ _
  simpa using count_true_le_busyBeaverOnes M _ h

example : ∃ N : ℕ, ∀ n ≥ N, n < busyBeaverOnes n ∧ n < busyBeaverSteps n :=
  busyBeaver_dominates_computable.1 id Computable.id
