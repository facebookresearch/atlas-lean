/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Morphisms from divisible to finite abelian groups

Multiplication by the order of a finite abelian group kills its elements.
A divisible source therefore has only the zero morphism to it.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

universe u

namespace AddCommGrpCat

/-- Every morphism from a divisible abelian group to a finite abelian group is zero. -/
theorem hom_eq_zero_of_divisibleBy_of_finite {A B : AddCommGrpCat.{u}}
    [DivisibleBy A ℕ] [Finite B] (f : A ⟶ B) : f = 0 := by
  apply AddCommGrpCat.hom_ext
  rw [AddCommGrpCat.hom_zero]
  apply AddMonoidHom.ext
  intro x
  have hCard : Nat.card B ≠ 0 := (Nat.card_pos (α := B)).ne'
  let y : A := DivisibleBy.div x (Nat.card B)
  have hy : Nat.card B • y = x := DivisibleBy.div_cancel x hCard
  change f.hom x = 0
  calc
    f.hom x = f.hom (Nat.card B • y) := congrArg (fun a : A => f.hom a) hy.symm
    _ = Nat.card B • f.hom y := map_nsmul f.hom (Nat.card B) y
    _ = 0 := card_nsmul_eq_zero'

end AddCommGrpCat
