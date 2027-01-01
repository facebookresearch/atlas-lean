/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SBISequence.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Coefficient functors and SBI diagrams

A zero-preserving functor maps the ordinary and cyclic objects and all three SBI
arrows. Coefficient transformations act at every degree.
Additivity enters only the additive comparison of morphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD uE vE

namespace CategoryTheory.NatSBIDiagram
open CategoryTheory.Limits

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Apply the coefficient functor to the objects and SBI arrows. -/
@[simps]
def mapCoefficientObj (X : NatSBIDiagram (A := C)) : NatSBIDiagram (A := D) where
  H n := F.obj (X.H n)
  HC n := F.obj (X.HC n)
  I n := F.map (X.I n)
  S n := F.map (X.S n)
  B n := F.map (X.B n)
  S_comp_B n := by rw [← F.map_comp, X.S_comp_B, F.map_zero]
  B_comp_I n := by rw [← F.map_comp, X.B_comp_I, F.map_zero]
  I_comp_S n := by rw [← F.map_comp, X.I_comp_S, F.map_zero]

/-- The ordinary and cyclic component maps determine coefficient transport. -/
@[simps]
def mapCoefficientHom {X Y : NatSBIDiagram (A := C)} (f : X ⟶ Y) :
    mapCoefficientObj F X ⟶ mapCoefficientObj F Y where
  hMap n := F.map (f.hMap n)
  hcMap n := F.map (f.hcMap n)
  I_naturality n := by simp only [mapCoefficientObj, ← F.map_comp, f.I_naturality]
  S_naturality n := by simp only [mapCoefficientObj, ← F.map_comp, f.S_naturality]
  B_naturality n := by simp only [mapCoefficientObj, ← F.map_comp, f.B_naturality]

/-- Zero-preserving coefficients act functorially on SBI diagrams in all degrees. -/
@[simps]
def mapCoefficients : NatSBIDiagram (A := C) ⥤ NatSBIDiagram (A := D) where
  obj := mapCoefficientObj F
  map := mapCoefficientHom F
  map_id X := by
    apply hom_ext
    · intro n
      change F.map (𝟙 (X.H n)) = 𝟙 (F.obj (X.H n))
      exact F.map_id (X.H n)
    · intro n
      change F.map (𝟙 (X.HC n)) = 𝟙 (F.obj (X.HC n))
      exact F.map_id (X.HC n)
  map_comp f g := by
    apply hom_ext
    · intro n
      change F.map ((f ≫ g).hMap n) =
        (mapCoefficientHom F f ≫ mapCoefficientHom F g).hMap n
      rw [comp_hMap, comp_hMap]
      change F.map (f.hMap n ≫ g.hMap n) = F.map (f.hMap n) ≫ F.map (g.hMap n)
      exact F.map_comp (f.hMap n) (g.hMap n)
    · intro n
      change F.map ((f ≫ g).hcMap n) =
        (mapCoefficientHom F f ≫ mapCoefficientHom F g).hcMap n
      rw [comp_hcMap, comp_hcMap]
      change F.map (f.hcMap n ≫ g.hcMap n) =
        F.map (f.hcMap n) ≫ F.map (g.hcMap n)
      exact F.map_comp (f.hcMap n) (g.hcMap n)

/-- Identity coefficients retain every SBI object and arrow. -/
@[simp]
lemma mapCoefficientObj_id (X : NatSBIDiagram (A := C)) :
    mapCoefficientObj (𝟭 C) X = X := by cases X; rfl

/-- Composition retains the twice-mapped SBI objects and arrows. -/
lemma mapCoefficientObj_comp (G : D ⥤ E) [G.PreservesZeroMorphisms]
    (X : NatSBIDiagram (A := C)) :
    mapCoefficientObj G (mapCoefficientObj F X) = mapCoefficientObj (F ⋙ G) X := rfl

/-- A coefficient transformation acts on both homology families. -/
@[simps]
def coefficientHom (G : C ⥤ D) [G.PreservesZeroMorphisms] (α : F ⟶ G)
    (X : NatSBIDiagram (A := C)) : mapCoefficientObj F X ⟶ mapCoefficientObj G X where
  hMap n := α.app (X.H n)
  hcMap n := α.app (X.HC n)
  I_naturality n := α.naturality (X.I n)
  S_naturality n := α.naturality (X.S n)
  B_naturality n := α.naturality (X.B n)

/-- Coefficient transformations commute with every SBI morphism. -/
lemma coefficientHom_naturality (G : C ⥤ D) [G.PreservesZeroMorphisms] (α : F ⟶ G)
    {X Y : NatSBIDiagram (A := C)} (f : X ⟶ Y) :
    mapCoefficientHom F f ≫ coefficientHom F G α Y =
      coefficientHom F G α X ≫ mapCoefficientHom G f := by
  apply hom_ext
  · intro n
    exact α.naturality (f.hMap n)
  · intro n
    exact α.naturality (f.hcMap n)

/-- A coefficient transformation gives a natural transformation of SBI functors. -/
@[simps]
def mapCoefficientNatTrans (G : C ⥤ D) [G.PreservesZeroMorphisms] (α : F ⟶ G) :
    mapCoefficients F ⟶ mapCoefficients G where
  app := coefficientHom F G α
  naturality {X Y} f := coefficientHom_naturality F G α f

/-- Identity coefficient transformations retain the identity in every SBI degree. -/
@[simp]
lemma coefficientHom_id (X : NatSBIDiagram (A := C)) :
    coefficientHom F F (𝟙 F) X = 𝟙 (mapCoefficientObj F X) := by
  apply hom_ext <;> intro n <;> rfl

/-- Coefficient transformations compose degreewise. -/
lemma coefficientHom_comp (G H : C ⥤ D) [G.PreservesZeroMorphisms]
    [H.PreservesZeroMorphisms] (α : F ⟶ G) (β : G ⟶ H)
    (X : NatSBIDiagram (A := C)) :
    coefficientHom F H (α ≫ β) X =
      coefficientHom F G α X ≫ coefficientHom G H β X := by
  apply hom_ext <;> intro n <;> rfl

/-- Identity transformations give the identity transformation on coefficient SBI diagrams. -/
@[simp]
lemma mapCoefficientNatTrans_id : mapCoefficientNatTrans F F (𝟙 F) = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  exact coefficientHom_id F X

/-- Composition of coefficient transformations is retained by the SBI functors. -/
lemma mapCoefficientNatTrans_comp (G H : C ⥤ D) [G.PreservesZeroMorphisms]
    [H.PreservesZeroMorphisms] (α : F ⟶ G) (β : G ⟶ H) :
    mapCoefficientNatTrans F H (α ≫ β) =
      mapCoefficientNatTrans F G α ≫ mapCoefficientNatTrans G H β := by
  apply NatTrans.ext
  funext X
  exact coefficientHom_comp F G H α β X

/-- A coefficient isomorphism yields an SBI isomorphism. -/
def coefficientIso (G : C ⥤ D) [G.PreservesZeroMorphisms] (α : F ≅ G)
    (X : NatSBIDiagram (A := C)) : mapCoefficientObj F X ≅ mapCoefficientObj G X where
  hom := coefficientHom F G α.hom X
  inv := coefficientHom G F α.inv X
  hom_inv_id := by
    rw [← coefficientHom_comp, α.hom_inv_id, coefficientHom_id]
  inv_hom_id := by
    rw [← coefficientHom_comp, α.inv_hom_id, coefficientHom_id]

/-- The degreewise coefficient isomorphisms give an SBI natural isomorphism. -/
def mapCoefficientNatIso (G : C ⥤ D) [G.PreservesZeroMorphisms] (α : F ≅ G) :
    mapCoefficients F ≅ mapCoefficients G :=
  NatIso.ofComponents (coefficientIso F G α) (by
    intro X Y f
    exact coefficientHom_naturality F G α.hom f)

end ZeroMorphisms

section Additive

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [F.Additive]

/-- Additive coefficients retain sums of SBI morphisms. -/
lemma mapCoefficientHom_add {X Y : NatSBIDiagram (A := C)} (f g : X ⟶ Y) :
    mapCoefficientHom F (f + g) = mapCoefficientHom F f + mapCoefficientHom F g := by
  apply hom_ext
  · intro n
    change F.map ((f + g).hMap n) =
      (mapCoefficientHom F f + mapCoefficientHom F g).hMap n
    rw [add_hMap, add_hMap]
    change F.map (f.hMap n + g.hMap n) = F.map (f.hMap n) + F.map (g.hMap n)
    exact F.map_add (f := f.hMap n) (g := g.hMap n)
  · intro n
    change F.map ((f + g).hcMap n) =
      (mapCoefficientHom F f + mapCoefficientHom F g).hcMap n
    rw [add_hcMap, add_hcMap]
    change F.map (f.hcMap n + g.hcMap n) = F.map (f.hcMap n) + F.map (g.hcMap n)
    exact F.map_add (f := f.hcMap n) (g := g.hcMap n)

/-- The SBI coefficient functor is additive when the coefficient functor is additive. -/
instance mapCoefficients_additive : (mapCoefficients F).Additive where
  map_add := by
    intro X Y f g
    change mapCoefficientHom F (f + g) =
      mapCoefficientHom F f + mapCoefficientHom F g
    exact mapCoefficientHom_add F f g

/-- Additive coefficients retain the integer-scaled ordinary component. -/
lemma mapCoefficientHom_zsmul_hMap {X Y : NatSBIDiagram (A := C)}
    (a : ℤ) (f : X ⟶ Y) (n : ℕ) :
    (mapCoefficientHom F (a • f)).hMap n = a • F.map (f.hMap n) := by
  change F.map ((a • f).hMap n) = a • F.map (f.hMap n)
  rw [zsmul_hMap]
  exact F.map_zsmul (f := f.hMap n) (r := a)

/-- Additive coefficients retain the integer-scaled cyclic component. -/
lemma mapCoefficientHom_zsmul_hcMap {X Y : NatSBIDiagram (A := C)}
    (a : ℤ) (f : X ⟶ Y) (n : ℕ) :
    (mapCoefficientHom F (a • f)).hcMap n = a • F.map (f.hcMap n) := by
  change F.map ((a • f).hcMap n) = a • F.map (f.hcMap n)
  rw [zsmul_hcMap]
  exact F.map_zsmul (f := f.hcMap n) (r := a)

end Additive
end CategoryTheory.NatSBIDiagram
