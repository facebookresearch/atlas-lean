/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Maps
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Category
public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Cofiber diagrams of original homotopy squares

The actual cofiber map respects vertical pasting. A diagram of filled arrows
therefore gives its original cofiber diagram whenever those particular cofibers
exist. The native inclusions form a natural transformation. In the homotopy
category the original arrow maps also form a natural transformation, using
exactly the supplied homotopies of the diagram.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w uI vI

namespace HomologicalComplex.CofiberSquare

open CategoryTheory homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]

namespace HomotopySquare

variable {A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃ : HomologicalComplex C c}
  {φ₀ : A₀ ⟶ B₀} {φ₁ : A₁ ⟶ B₁} {φ₂ : A₂ ⟶ B₂} {φ₃ : A₃ ⟶ B₃}
  [HasHomotopyCofiber φ₀] [HasHomotopyCofiber φ₁]
  [HasHomotopyCofiber φ₂] [HasHomotopyCofiber φ₃]

/-- The original identity fill gives the identity of the actual cofiber. -/
@[simp]
lemma map_id : (id φ₀).map = 𝟙 (homotopyCofiber φ₀) := by
  apply CofiberSquare.hom_ext φ₀
  · intro i j hji
    simp only [map_f, inlX_mapX, id_left, id_hom, HomologicalComplex.id_f,
      Category.id_comp, zero_comp, add_zero, Category.comp_id]
  · intro j
    simp only [map_f, inrX_mapX, id_right, HomologicalComplex.id_f,
      Category.id_comp, Category.comp_id]

/-- The original two transported corrections give the composite of the actual cofiber maps. -/
lemma map_comp (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) :
    (s.comp t).map = s.map ≫ t.map := by
  apply CofiberSquare.hom_ext φ₀
  · intro i j hji
    calc
      inlX φ₀ i j hji ≫ (s.comp t).map.f j =
          s.left.f i ≫ t.left.f i ≫ inlX φ₂ i j hji +
            (s.homotopy.hom i j ≫ t.right.f j +
              s.left.f i ≫ t.homotopy.hom i j) ≫ inrX φ₂ j := by
        simp only [map_f, inlX_mapX, comp_left, comp_hom,
          HomologicalComplex.comp_f, Category.assoc]
      _ = (s.left.f i ≫ inlX φ₁ i j hji + s.homotopy.hom i j ≫ inrX φ₁ j) ≫
          t.mapX j := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          inlX_mapX, inrX_mapX]
        abel
      _ = (inlX φ₀ i j hji ≫ s.mapX j) ≫ t.mapX j :=
        congrArg (fun f => f ≫ t.mapX j) (s.inlX_mapX i j hji).symm
      _ = inlX φ₀ i j hji ≫ (s.map ≫ t.map).f j := by
        change (inlX φ₀ i j hji ≫ s.mapX j) ≫ t.mapX j =
          inlX φ₀ i j hji ≫ (s.mapX j ≫ t.mapX j)
        exact Category.assoc _ _ _
  · intro j
    calc
      inrX φ₀ j ≫ (s.comp t).map.f j = s.right.f j ≫ t.right.f j ≫ inrX φ₂ j := by
        simp only [map_f, inrX_mapX, comp_right, HomologicalComplex.comp_f, Category.assoc]
      _ = (s.right.f j ≫ inrX φ₁ j) ≫ t.mapX j := by
        simp only [Category.assoc, inrX_mapX]
      _ = (inrX φ₀ j ≫ s.mapX j) ≫ t.mapX j :=
        congrArg (fun f => f ≫ t.mapX j) (s.inrX_mapX j).symm
      _ = inrX φ₀ j ≫ (s.map ≫ t.map).f j := by
        change (inrX φ₀ j ≫ s.mapX j) ≫ t.mapX j =
          inrX φ₀ j ≫ (s.mapX j ≫ t.mapX j)
        exact Category.assoc _ _ _

/-- Three original filled squares paste to their ordered three cofiber maps. -/
lemma map_three (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂)
    (u : HomotopySquare φ₂ φ₃) :
    ((s.comp t).comp u).map = s.map ≫ t.map ≫ u.map := by
  rw [map_comp, map_comp, Category.assoc]

end HomotopySquare

namespace HomotopyArrow

variable {I : Type uI} [Category.{vI} I] (J : I ⥤ HomotopyArrow C c)
  [∀ X, HasHomotopyCofiber (J.obj X).hom]

/-- The specified actual cofibers and original filled-square maps form a cofiber diagram. -/
def cofiberFunctor : I ⥤ HomologicalComplex C c where
  obj X := homotopyCofiber (J.obj X).hom
  map f := (J.map f).map
  map_id := by
    intro X
    rw [J.map_id]
    exact HomotopySquare.map_id
  map_comp := by
    intro X Y Z f g
    rw [J.map_comp]
    exact HomotopySquare.map_comp (J.map f) (J.map g)

/-- The diagram map is the actual cofiber map of the original chosen fill. -/
@[simp]
lemma cofiberFunctor_map {X Y : I} (f : X ⟶ Y) :
    (cofiberFunctor J).map f = (J.map f).map := rfl

/-- The original native inclusions give the natural target-to-cofiber transformation. -/
def inrNatTrans : J ⋙ targetFunctor ⟶ cofiberFunctor J where
  app X := inr (J.obj X).hom
  naturality := by
    intro X Y f
    exact (HomotopySquare.inr_map (J.map f)).symm

/-- The inclusion transformation retains the original cofiber inclusion at each object. -/
@[simp]
lemma inrNatTrans_app (X : I) : (inrNatTrans J).app X = inr (J.obj X).hom := rfl

/-- Every original chosen fill gives the strict inclusion square of the cofiber diagram. -/
lemma inrNatTrans_naturality {X Y : I} (f : X ⟶ Y) :
    (J.map f).right ≫ inr (J.obj Y).hom =
      inr (J.obj X).hom ≫ (cofiberFunctor J).map f :=
  (HomotopySquare.inr_map (J.map f)).symm

/-- The original arrow maps form a natural transformation in the native homotopy category. -/
def quotientArrowNatTrans :
    (J ⋙ sourceFunctor) ⋙ HomotopyCategory.quotient C c ⟶
      (J ⋙ targetFunctor) ⋙ HomotopyCategory.quotient C c where
  app X := (HomotopyCategory.quotient C c).map (J.obj X).hom
  naturality := by
    intro X Y f
    change (HomotopyCategory.quotient C c).map (J.map f).left ≫
        (HomotopyCategory.quotient C c).map (J.obj Y).hom =
      (HomotopyCategory.quotient C c).map (J.obj X).hom ≫
        (HomotopyCategory.quotient C c).map (J.map f).right
    have hh := HomotopyCategory.eq_of_homotopy _ _ (J.map f).homotopy
    simpa only [Functor.map_comp] using hh.symm

/-- The quotient transformation retains the original arrow map at each object. -/
@[simp]
lemma quotientArrowNatTrans_app (X : I) :
    (quotientArrowNatTrans J).app X = (HomotopyCategory.quotient C c).map (J.obj X).hom := rfl

end HomotopyArrow
end HomologicalComplex.CofiberSquare
