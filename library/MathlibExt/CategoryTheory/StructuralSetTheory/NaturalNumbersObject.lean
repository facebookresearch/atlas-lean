/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Natural numbers objects and subobject induction

The natural numbers object is specified by its recursion universal property. Its carrier is
an object of the ambient category, with no identification with the external type `Nat`.
The universal property implies induction for subobjects containing zero and closed under
successor. Natural numbers objects are uniquely isomorphic.

This is the unparametrized universal property. Structural set theories without cartesian
closure require a parametrized version of recursion.

## References

* [M. Shulman, *Comparing material and structural set theories*
    (§3, structural infinity, p. 12, and §6, induction, p. 20)][shulman2018materialStructural]
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.StructuralSetTheory

open Limits

universe v u

variable (C : Type u) [Category.{v} C] [HasTerminal C]

/-- A natural numbers object, with the usual unparametrized recursion universal property.
No external well-foundedness or standardness of its carrier is assumed.

Source: [M. Shulman, *Comparing material and structural set theories*
  (§3, structural infinity, p. 12)][shulman2018materialStructural]. -/
structure NaturalNumbersObject where
  /-- The object of natural numbers. -/
  obj : C
  /-- Zero as a global element. -/
  zero : ⊤_ C ⟶ obj
  /-- The successor morphism. -/
  succ : obj ⟶ obj
  /-- Unique recursion into any pointed endomorphism. -/
  recursion : ∀ (X : C) (z : ⊤_ C ⟶ X) (s : X ⟶ X),
    ∃! f : obj ⟶ X, zero ≫ f = z ∧ succ ≫ f = f ≫ s

namespace NaturalNumbersObject

variable {C} (N : NaturalNumbersObject C)

/-- The unique recursion morphism from a natural numbers object. -/
def recMap {X : C} (z : ⊤_ C ⟶ X) (s : X ⟶ X) : N.obj ⟶ X :=
  (N.recursion X z s).choose

/-- Composing zero with the natural numbers object recursion morphism gives the chosen
global initial value in the target object. -/
@[reassoc (attr := simp)]
theorem zero_recMap {X : C} (z : ⊤_ C ⟶ X) (s : X ⟶ X) : N.zero ≫ N.recMap z s = z :=
  (N.recursion X z s).choose_spec.1.1

/-- The recursion morphism intertwines the natural numbers object successor with the
chosen target endomorphism. -/
@[reassoc (attr := simp)]
theorem succ_recMap {X : C} (z : ⊤_ C ⟶ X) (s : X ⟶ X) :
    N.succ ≫ N.recMap z s = N.recMap z s ≫ s :=
  (N.recursion X z s).choose_spec.1.2

/-- Any morphism satisfying the recursion equations is the chosen recursion morphism. -/
theorem recMap_unique {X : C} (z : ⊤_ C ⟶ X) (s : X ⟶ X) (f : N.obj ⟶ X)
    (hz : N.zero ≫ f = z) (hs : N.succ ≫ f = f ≫ s) : f = N.recMap z s :=
  (N.recursion X z s).choose_spec.2 f ⟨hz, hs⟩

/-- An endomorphism preserving zero and successor is the identity. -/
theorem endomorphism_eq_id (f : N.obj ⟶ N.obj) (hz : N.zero ≫ f = N.zero)
    (hs : N.succ ≫ f = f ≫ N.succ) : f = 𝟙 N.obj := by
  apply (N.recMap_unique N.zero N.succ f hz hs).trans
  exact (N.recMap_unique N.zero N.succ (𝟙 N.obj) (by simp) (by simp)).symm

/-- The canonical isomorphism between two natural numbers objects. -/
def iso (M : NaturalNumbersObject C) : N.obj ≅ M.obj where
  hom := N.recMap M.zero M.succ
  inv := M.recMap N.zero N.succ
  hom_inv_id := N.endomorphism_eq_id _ (by simp) (by simp [Category.assoc])
  inv_hom_id := M.endomorphism_eq_id _ (by simp) (by simp [Category.assoc])

/-- A subobject containing zero and closed under successor is the whole natural numbers object.
Closure is expressed by factorization of the successor of the inclusion, so induction only
quantifies over internal subobjects.

Source: [M. Shulman, *Comparing material and structural set theories*
(§6, discussion of the induction axiom, p. 20)][shulman2018materialStructural]. -/
theorem subobject_eq_top (S : Subobject N.obj) (hz : S.Factors N.zero)
    (hs : S.Factors (S.arrow ≫ N.succ)) : S = ⊤ := by
  let z := S.factorThru N.zero hz
  let s := S.factorThru (S.arrow ≫ N.succ) hs
  let f := N.recMap z s
  have hf : f ≫ S.arrow = 𝟙 N.obj := by
    apply N.endomorphism_eq_id
    · simp [f, z]
    · calc
        N.succ ≫ f ≫ S.arrow = f ≫ s ≫ S.arrow := by simp [f]
        _ = (f ≫ S.arrow) ≫ N.succ := by simp [s, Category.assoc]
  have hid : S.Factors (𝟙 N.obj) := (Subobject.factors_iff S _).mpr ⟨f, hf⟩
  apply le_antisymm le_top
  apply Subobject.le_of_factors
  simpa using Subobject.factors_of_factors_right (⊤ : Subobject N.obj).arrow hid

end NaturalNumbersObject

end CategoryTheory.StructuralSetTheory
