/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.EqualLengthStateCollisionClockGauges
public meta import CSLibExt.Computability.Automata.EqualLengthStateCollisionClockGauges

import Mathlib.Tactic
open CollisionClock

private def first : Bool → Bool → Bool := fun a x => xor x a
private def second : Bool → Bool → Bool := fun a x => xor x (!a)

example : endpoint first false [true,false,false] = true := by decide
example : endpoint second false [true,false,false] = false := by decide
example : ¬∃ f : Bool ≃ Bool, ∀ x, f (first false x) = second false (f x) := by
  rintro ⟨f,s⟩; have h:=s false; change f false = !(f false) at h
  cases eq : f false <;> simp [eq] at h
