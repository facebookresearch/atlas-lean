/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TotalPut.PutSurjectivity

open Bidirectional.TotalPut

-- The first projection is onto, but no fixed source reaches both outputs.
example : PutSurjectivity (fun (s : Bool) (_ : Unit) ↦ s) ∧
    ∀ s : Bool, ¬ Function.Surjective (fun _ : Unit ↦ s) := by
  refine ⟨(putSurjectivity_iff _).mpr (fun t ↦ ⟨(t, ()), rfl⟩), ?_⟩
  intro s h
  obtain ⟨_, he⟩ := h (!s)
  cases s <;> contradiction

example : ¬ PutSurjectivity (fun _ _ : Bool ↦ false) := by
  intro h
  obtain ⟨_, he⟩ := (putSurjectivity_iff _).mp h true
  exact Bool.false_ne_true he

example (p : Empty → Empty → Empty) : PutSurjectivity p := fun t ↦ nomatch t

example (p : Unit → Empty → Unit) : ¬ PutSurjectivity p := by
  intro h
  obtain ⟨_, v, _⟩ := h ()
  exact v.elim
