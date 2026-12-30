/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/CategoryTheory/Localization/DerivingAdjoints.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Upstream project authors: Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie.
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction

/-!
# Adjunctions on complexes and homotopy categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.Adjunction

variable {ι : Type*} {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]

/-- An adjunction `G ⊣ F` of additive functors induces an adjunction between the functors on
categories of homological complexes, with unit and counit given in each degree by those of the
original adjunction. -/
public def mapHomologicalComplexAdjunction (adj : G ⊣ F) (c : ComplexShape ι) :
    G.mapHomologicalComplex c ⊣ F.mapHomologicalComplex c where
  unit :=
    { app := fun X =>
        { f := fun n => adj.unit.app (X.X n)
          comm' := fun i j _ => by simp }
      naturality := fun X Y f => by ext n; simp }
  counit :=
    { app := fun Y =>
        { f := fun n => adj.counit.app (Y.X n)
          comm' := fun i j _ => by simp }
      naturality := fun X Y f => by ext n; simp }
  left_triangle_components := by intro X; ext n; simp
  right_triangle_components := by intro Y; ext n; simp

/-- The transpose of a morphism of complexes is its degreewise transpose. -/
private lemma mapHomologicalComplexAdjunction_homEquiv_symm_f (adj : G ⊣ F) (c : ComplexShape ι)
    {X : HomologicalComplex B c} {Y : HomologicalComplex A c}
    (f : X ⟶ (F.mapHomologicalComplex c).obj Y) (n : ι) :
    (((mapHomologicalComplexAdjunction adj c).homEquiv X Y).symm f).f n =
      (adj.homEquiv _ _).symm (f.f n) := rfl

/-- A morphism of complexes has a unique degreewise transpose, namely its transpose. -/
private lemma mapHomologicalComplexAdjunction_homEquiv_symm_eq (adj : G ⊣ F) (c : ComplexShape ι)
    {X : HomologicalComplex B c} {Y : HomologicalComplex A c}
    (f : X ⟶ (F.mapHomologicalComplex c).obj Y)
    (g : (G.mapHomologicalComplex c).obj X ⟶ Y) (h : ∀ n, f.f n = adj.homEquiv _ _ (g.f n)) :
    ((mapHomologicalComplexAdjunction adj c).homEquiv X Y).symm f = g := by
  ext n
  rw [mapHomologicalComplexAdjunction_homEquiv_symm_f, h n, Equiv.symm_apply_apply]

/-- **The unit of the induced adjunction on complexes is degreewise the unit.** True by
definition; it is a declaration of its own so that a consumer never unfolds
`mapHomologicalComplexAdjunction` inside a larger computation. -/
public lemma mapHomologicalComplexAdjunction_unit_app_f (adj : G ⊣ F) (c : ComplexShape ι)
    (X : HomologicalComplex B c) (n : ι) :
    ((mapHomologicalComplexAdjunction adj c).unit.app X).f n = adj.unit.app (X.X n) := rfl

/-- **The unit of the induced adjunction on complexes, at a complex concentrated in one degree,
is the unit of the original adjunction.** Conjugating the unit at
`CategoryTheory.HomologicalComplex.single B c j` by the two identifications
`CategoryTheory.HomologicalComplex.singleMapHomologicalComplex` of `single` with `G` and with `F`
returns `single` of the unit at the object.

Both sides are maps of complexes, so this is a degreewise check: away from `j` the source is the
zero object, and in degree `j` the two identifications are the canonical isomorphisms of
`CategoryTheory.HomologicalComplex.singleObjXSelf`, against which the naturality of the unit is
exactly the claim. -/
public lemma mapHomologicalComplexAdjunction_unit_app_single [Limits.HasZeroObject A]
    [Limits.HasZeroObject B] (adj : G ⊣ F) (c : ComplexShape ι) [DecidableEq ι] (j : ι) (M : B) :
    (mapHomologicalComplexAdjunction adj c).unit.app ((HomologicalComplex.single B c j).obj M) ≫
        (F.mapHomologicalComplex c).map
          ((HomologicalComplex.singleMapHomologicalComplex G c j).hom.app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex F c j).hom.app (G.obj M) =
      (HomologicalComplex.single B c j).map (adj.unit.app M) := by
  ext n
  by_cases hn : n = j
  · subst hn
    simp [mapHomologicalComplexAdjunction_unit_app_f,
      HomologicalComplex.single_map_f_self]
  · exact (HomologicalComplex.isZero_single_obj_X c j M n hn).eq_of_src _ _

/-- An adjunction `G ⊣ F` of additive functors induces an adjunction between the functors on
homotopy categories, with unit and counit the classes of those of the induced adjunction on
complexes. -/
public noncomputable def mapHomotopyCategoryAdjunction (adj : G ⊣ F) (c : ComplexShape ι) :
    G.mapHomotopyCategory c ⊣ F.mapHomotopyCategory c where
  unit := Quotient.natTransLift _
    (Functor.whiskerRight (mapHomologicalComplexAdjunction adj c).unit
      (HomotopyCategory.quotient B c))
  counit := Quotient.natTransLift _
    (Functor.whiskerRight (mapHomologicalComplexAdjunction adj c).counit
      (HomotopyCategory.quotient A c))
  left_triangle_components := by
    rintro ⟨X⟩
    exact ((HomotopyCategory.quotient A c).map_comp _ _).symm.trans
      ((congrArg _ ((mapHomologicalComplexAdjunction adj c).left_triangle_components X)).trans
        ((HomotopyCategory.quotient A c).map_id _))
  right_triangle_components := by
    rintro ⟨Y⟩
    exact ((HomotopyCategory.quotient B c).map_comp _ _).symm.trans
      ((congrArg _ ((mapHomologicalComplexAdjunction adj c).right_triangle_components Y)).trans
        ((HomotopyCategory.quotient B c).map_id _))

/-- The transpose of the class of a morphism of complexes is the class of its transpose. -/
private lemma mapHomotopyCategoryAdjunction_homEquiv_symm_quotient_map (adj : G ⊣ F)
    (c : ComplexShape ι) {X : HomotopyCategory B c} {Y : HomotopyCategory A c}
    (f : X.as ⟶ (F.mapHomologicalComplex c).obj Y.as) :
    ((mapHomotopyCategoryAdjunction adj c).homEquiv X Y).symm
        ((HomotopyCategory.quotient B c).map f) =
      (HomotopyCategory.quotient A c).map
        (((mapHomologicalComplexAdjunction adj c).homEquiv X.as Y.as).symm f) := rfl

end CategoryTheory.Adjunction
