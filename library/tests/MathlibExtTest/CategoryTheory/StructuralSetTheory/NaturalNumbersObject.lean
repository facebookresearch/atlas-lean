/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.StructuralSetTheory.NaturalNumbersObject
import Mathlib.CategoryTheory.Limits.Types.Products
import Batteries.Tactic.Lint

/-! A concrete natural numbers object in types and diagnostics for subobject induction. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.StructuralSetTheory

namespace NaturalNumbersObjectTests

/-- The standard natural numbers instantiate the categorical recursion interface in `Type`. -/
noncomputable def typesNat : NaturalNumbersObject (Type 0) where
  obj := ℕ
  zero := ↾fun _ => 0
  succ := ↾Nat.succ
  recursion X z s := by
    let t : ⊤_ (Type 0) := Types.terminalIso.inv PUnit.unit
    have ht (y : ⊤_ (Type 0)) : y = t :=
      Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    let f : ℕ ⟶ X := ↾fun n => Nat.rec (z t) (fun _ x => s x) n
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · ext y
      change z t = z y
      rw [ht y]
    · ext n
      rfl
    · rintro g ⟨hz, hs⟩
      ext n
      induction n with
      | zero =>
          change g 0 = z t
          exact congrArg (fun h : ⊤_ (Type 0) ⟶ X => h t) hz
      | succ n ih =>
          change g (n + 1) = s (f n)
          have h := congrArg (fun h : ℕ ⟶ X => h n) hs
          change g (n + 1) = s (g n) at h
          exact h.trans (congrArg (fun x => s x) ih)

end NaturalNumbersObjectTests

#print axioms CategoryTheory.StructuralSetTheory.NaturalNumbersObject.subobject_eq_top
#print axioms CategoryTheory.StructuralSetTheory.NaturalNumbersObject.iso
#print axioms NaturalNumbersObjectTests.typesNat

#lint only unusedArguments in MathlibExt.CategoryTheory.StructuralSetTheory.NaturalNumbersObject
