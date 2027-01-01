/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Int.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Natural cofinal cutoffs in the reversed integer order

The natural cutoff inclusion has right adjoint the nonnegative integer part,
so the natural cutoffs are initial.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Limits

/-- The original natural cutoff is the same integer in the reversed integer order. -/
def naturalIntegerCutoffs : ℕᵒᵖ ⥤ OrderDual ℤ where
  obj n := Int.ofNat (unop n)
  map {n m} f := homOfLE (X := OrderDual ℤ) (by
    change (Int.ofNat (unop m) : ℤ) ≤ Int.ofNat (unop n)
    exact Int.ofNat_le.mpr (le_of_op_hom (X := ℕ) f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The right adjoint retains the actual nonnegative part of an integer cutoff. -/
def integerNaturalCutoffs : OrderDual ℤ ⥤ ℕᵒᵖ where
  obj z := op ((z : ℤ).toNat)
  map {z w} f := opHomOfLE (X := ℕ) (by
    have h : z ≤ w := @leOfHom (OrderDual ℤ) _ z w f
    have h' : OrderDual.ofDual w ≤ OrderDual.ofDual z :=
      (@OrderDual.ofDual_le_ofDual ℤ _ w z).mpr h
    change (OrderDual.ofDual w).toNat ≤ (OrderDual.ofDual z).toNat
    exact Int.toNat_le_toNat h')
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The actual unit/counit inequalities give the native cutoff adjunction. -/
def naturalIntegerCutoffsAdjunction : naturalIntegerCutoffs ⊣ integerNaturalCutoffs where
  unit :=
    { app := fun n => eqToHom (by
        change n = op ((Int.ofNat (unop n)).toNat)
        exact ((congrArg (op : ℕ → ℕᵒᵖ) (Int.toNat_natCast (unop n))).trans
          (Opposite.op_unop n)).symm)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  counit :=
    { app := fun z => homOfLE (X := OrderDual ℤ) (by
        rw [Functor.comp_obj, Functor.id_obj]
        have h : OrderDual.ofDual z ≤
            OrderDual.ofDual (naturalIntegerCutoffs.obj (integerNaturalCutoffs.obj z)) :=
          Int.self_le_toNat (OrderDual.ofDual z)
        exact (@OrderDual.ofDual_le_ofDual ℤ _ z
          (naturalIntegerCutoffs.obj (integerNaturalCutoffs.obj z))).mp h)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  left_triangle_components _ := Subsingleton.elim _ _
  right_triangle_components _ := Subsingleton.elim _ _

/-- Native adjunction cofinality makes natural cutoffs initial in the reversed integer order. -/
instance naturalIntegerCutoffs_initial : naturalIntegerCutoffs.Initial :=
  Functor.initial_of_adjunction naturalIntegerCutoffsAdjunction

end CategoryTheory.Limits
