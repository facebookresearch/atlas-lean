/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.ClassCount

/-! Check the class estimate in dimension one on a singleton, with
identity connectors and a common eigenvalue. -/

open MetaMathlibExt.SpecialLinearGrowth Matrix
open scoped MatrixGroups

example {E : Type*} [Field E] : Fintype.card Unit ≤ classLimit 1 := by
  let x (_ : Unit) (_ : Option Unit) := (1 : GL Unit E)
  have h (a : Unit) : Function.Injective (classTest (x a) (x a) (x a) 1) := by
    intro v w eq
    ext ⟨i,j⟩
    simpa [x, classTest, link, Subsingleton.elim i j] using congrFun eq (none,j)
  simpa using class_fiber x x 1 (v := fun _ => 1)
    (by intro a i; simp [x, Framed]) (Function.injective_of_subsingleton _) h
    (fun _ _ _ => rfl)
