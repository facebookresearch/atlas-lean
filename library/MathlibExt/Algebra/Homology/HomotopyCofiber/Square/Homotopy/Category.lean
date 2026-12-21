/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Pasting
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Maps

/-!
# The category of arrows with original homotopy squares

Objects are actual chain maps. Morphisms retain both endpoint maps and their
chosen native homotopy. Vertical pasting gives the category structure. The
source and target functors retain the original maps, while the native arrow
category enters through commuting squares with zero correction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory

/-- An object is an original chain map with its two original complexes. -/
structure HomotopyArrow (C : Type u) [Category.{v} C] [Preadditive C]
    {ι : Type w} (c : ComplexShape ι) where
  /-- The original source complex. -/
  source : HomologicalComplex C c
  /-- The original target complex. -/
  target : HomologicalComplex C c
  /-- The original chain map. -/
  hom : source ⟶ target

namespace HomotopyArrow

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}

/-- The original chain map gives an object of the filled-arrow category. -/
def of {A B : HomologicalComplex C c} (φ : A ⟶ B) : HomotopyArrow C c :=
  ⟨A, B, φ⟩

/-- The original source is retained by the object constructor. -/
@[simp]
lemma of_source {A B : HomologicalComplex C c} (φ : A ⟶ B) : (of φ).source = A := rfl

/-- The original target is retained by the object constructor. -/
@[simp]
lemma of_target {A B : HomologicalComplex C c} (φ : A ⟶ B) : (of φ).target = B := rfl

/-- The original map is retained by the object constructor. -/
@[simp]
lemma of_hom {A B : HomologicalComplex C c} (φ : A ⟶ B) : (of φ).hom = φ := rfl

/-- Original homotopy squares and their vertical pasting form the filled-arrow category. -/
instance instCategoryHomotopyArrow : Category (HomotopyArrow C c) where
  Hom X Y := HomotopySquare X.hom Y.hom
  id X := HomotopySquare.id X.hom
  comp f g := f.comp g
  id_comp := by
    intro X Y f
    exact HomotopySquare.id_comp f
  comp_id := by
    intro X Y f
    exact HomotopySquare.comp_id f
  assoc := by
    intro W X Y Z f g h
    exact HomotopySquare.comp_assoc f g h

/-- Every identity morphism retains the original source identity. -/
@[simp]
lemma id_left (X : HomotopyArrow C c) : (𝟙 X : X ⟶ X).left = 𝟙 X.source := rfl

/-- Every identity morphism retains the original target identity. -/
@[simp]
lemma id_right (X : HomotopyArrow C c) : (𝟙 X : X ⟶ X).right = 𝟙 X.target := rfl

/-- Every composite retains the original source-map composite. -/
@[simp]
lemma comp_left {X Y Z : HomotopyArrow C c} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).left = f.left ≫ g.left := rfl

/-- Every composite retains the original target-map composite. -/
@[simp]
lemma comp_right {X Y Z : HomotopyArrow C c} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).right = f.right ≫ g.right := rfl

/-- The source functor retains every original source complex and source map. -/
def sourceFunctor : HomotopyArrow C c ⥤ HomologicalComplex C c where
  obj X := X.source
  map f := f.left
  map_id := by
    intro X
    rfl
  map_comp := by
    intro X Y Z f g
    rfl

/-- The target functor retains every original target complex and target map. -/
def targetFunctor : HomotopyArrow C c ⥤ HomologicalComplex C c where
  obj X := X.target
  map f := f.right
  map_id := by
    intro X
    rfl
  map_comp := by
    intro X Y Z f g
    rfl

/-- The native arrow category enters through its original commuting squares. -/
def strictFunctor : Arrow (HomologicalComplex C c) ⥤ HomotopyArrow C c where
  obj X := ⟨X.left, X.right, X.hom⟩
  map f := HomotopySquare.ofComm f.left f.right f.w.symm
  map_id := by
    intro X
    apply HomotopySquare.ext
    · rfl
    · rfl
    · intro i j
      rfl
  map_comp := by
    intro X Y Z f g
    apply HomotopySquare.ext
    · rfl
    · rfl
    · intro i j
      simp only [HomotopySquare.ofComm_hom, HomotopySquare.comp_hom,
        zero_comp, comp_zero, add_zero]

/-- The strict-arrow functor retains every original source map. -/
@[simp]
lemma strictFunctor_map_left {X Y : Arrow (HomologicalComplex C c)} (f : X ⟶ Y) :
    ((strictFunctor (C := C) (c := c)).map f).left = f.left := rfl

/-- The strict-arrow functor retains every original target map. -/
@[simp]
lemma strictFunctor_map_right {X Y : Arrow (HomologicalComplex C c)} (f : X ⟶ Y) :
    ((strictFunctor (C := C) (c := c)).map f).right = f.right := rfl

/-- The strict-arrow functor retains the native zero correction at every pair of degrees. -/
@[simp]
lemma strictFunctor_map_hom {X Y : Arrow (HomologicalComplex C c)} (f : X ⟶ Y)
    (i j : ι) : ((strictFunctor (C := C) (c := c)).map f).homotopy.hom i j = 0 := rfl

end HomotopyArrow
end HomologicalComplex.CofiberSquare
