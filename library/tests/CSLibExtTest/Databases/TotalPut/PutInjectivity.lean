/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TotalPut.PutInjectivity

open Bidirectional.TotalPut

-- Equality with the source distinguishes views locally, but both diagonal pairs return true.
example : PutInjectivity (fun s v : Bool ↦ s == v) ∧
    (false == false) = (true == true) := by
  refine ⟨(putInjectivity_iff _).mpr ?_, rfl⟩
  decide

-- Ignoring the view violates injectivity at even a single source.
example : ¬ PutInjectivity (fun (s : Unit) (_ : Bool) ↦ s) := by
  intro h
  exact Bool.false_ne_true ((putInjectivity_iff _).mp h () false true rfl)

example (p : Bool → Empty → Bool) : PutInjectivity p :=
  fun _ v ↦ nomatch v
