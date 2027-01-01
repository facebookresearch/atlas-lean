/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TotalPut.PutTwice

open Bidirectional.TotalPut

-- Disjunction satisfies PutTwice but does not let the last of two distinct views win.
example :
    let p := fun s v : Bool ↦ s || v
    PutTwice p ∧ p (p false true) false ≠ p false false := by
  intro p
  refine ⟨(putTwice_iff _).mpr ?_, Ne.symm Bool.false_ne_true⟩
  intro v
  funext s
  cases s <;> cases v <;> rfl

-- Negation undoes the first update instead of leaving its result unchanged.
example : ¬ PutTwice (fun (s : Bool) (_ : Unit) ↦ !s) := by
  intro h
  exact Bool.false_ne_true (congrFun ((putTwice_iff _).mp h ()) false)

example (p : Bool → Empty → Bool) : PutTwice p := fun _ v ↦ nomatch v
