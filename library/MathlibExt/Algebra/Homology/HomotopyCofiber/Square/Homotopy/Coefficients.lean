/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Functor
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Images
public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Coefficients

/-!
# Additive coefficients and original filled cofiber squares

The native functor maps the original homotopy components. Its comparison of
actual cofibers intertwines the filled-square maps, including the positive
correction. Vertical pasting commutes with coefficients. Image cofibers use
only the binary biproducts earned from the specified source cofibers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD w

namespace HomologicalComplex.CofiberSquare.HomotopySquare

open CategoryTheory homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {A₀ B₀ A₁ B₁ A₂ B₂ : HomologicalComplex C c}
  {φ₀ : A₀ ⟶ B₀} {φ₁ : A₁ ⟶ B₁} {φ₂ : A₂ ⟶ B₂}

/-- The native additive functor maps both original maps and the original chosen homotopy. -/
def mapCoefficients (s : HomotopySquare φ₀ φ₁) (F : C ⥤ D) [F.Additive] :
    HomotopySquare ((F.mapHomologicalComplex c).map φ₀)
      ((F.mapHomologicalComplex c).map φ₁) where
  left := (F.mapHomologicalComplex c).map s.left
  right := (F.mapHomologicalComplex c).map s.right
  homotopy :=
    (Homotopy.ofEq ((F.mapHomologicalComplex c).map_comp φ₀ s.right).symm).trans
      ((F.mapHomotopy s.homotopy).trans
        (Homotopy.ofEq ((F.mapHomologicalComplex c).map_comp s.left φ₁)))

/-- The mapped source map is the actual native complex-functor image. -/
@[simp]
lemma mapCoefficients_left (s : HomotopySquare φ₀ φ₁) (F : C ⥤ D) [F.Additive] :
    (s.mapCoefficients F).left = (F.mapHomologicalComplex c).map s.left := rfl

/-- The mapped target map is the actual native complex-functor image. -/
@[simp]
lemma mapCoefficients_right (s : HomotopySquare φ₀ φ₁) (F : C ⥤ D) [F.Additive] :
    (s.mapCoefficients F).right = (F.mapHomologicalComplex c).map s.right := rfl

/-- The mapped correction component is the original functor image at the original two degrees. -/
@[simp]
lemma mapCoefficients_hom (s : HomotopySquare φ₀ φ₁) (F : C ⥤ D) [F.Additive] (i j : ι) :
    (s.mapCoefficients F).homotopy.hom i j = F.map (s.homotopy.hom i j) := by
  simp only [mapCoefficients, Homotopy.trans, Homotopy.ofEq,
    Functor.mapHomotopy, zero_add, add_zero]

/-- The original identity fill is retained by every additive coefficient functor. -/
lemma mapCoefficients_id (F : C ⥤ D) [F.Additive] :
    (id φ₀).mapCoefficients F = id ((F.mapHomologicalComplex c).map φ₀) := by
  apply HomotopySquare.ext
  · simp only [mapCoefficients_left, id_left, Functor.map_id]
  · simp only [mapCoefficients_right, id_right, Functor.map_id]
  · intro i j
    simp only [mapCoefficients_hom, id_hom, F.map_zero]

/-- Original vertical pasting is retained by the native additive coefficient functor. -/
lemma mapCoefficients_comp (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂)
    (F : C ⥤ D) [F.Additive] :
    (s.comp t).mapCoefficients F = (s.mapCoefficients F).comp (t.mapCoefficients F) := by
  apply HomotopySquare.ext
  · simp only [mapCoefficients_left, comp_left, Functor.map_comp]
  · simp only [mapCoefficients_right, comp_right, Functor.map_comp]
  · intro i j
    simp only [mapCoefficients_hom, comp_hom, mapCoefficients_left,
      mapCoefficients_right, F.map_add, F.map_comp] <;> rfl

attribute [local instance] CofiberSquare.mappedCofiberData

variable [HasHomotopyCofiber φ₀] [HasHomotopyCofiber φ₁]

/-- The native comparison of actual cofibers intertwines the whole original filled-square map. -/
lemma map_coefficients (s : HomotopySquare φ₀ φ₁) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).map s.map ≫ (mapHomologicalComplexObjIso φ₁ F).hom =
      (mapHomologicalComplexObjIso φ₀ F).hom ≫ (s.mapCoefficients F).map := by
  apply HomologicalComplex.hom_ext
  intro j
  apply CofiberSquare.mapped_coordinate_hom_ext φ₀ F j
  · intro i hji
    change F.map (inlX φ₀ i j hji) ≫
        (F.map (s.map.f j) ≫ (mapHomologicalComplexObjIso φ₁ F).hom.f j) =
      F.map (inlX φ₀ i j hji) ≫
        ((mapHomologicalComplexObjIso φ₀ F).hom.f j ≫ (s.mapCoefficients F).map.f j)
    calc
      _ = F.map (inlX φ₀ i j hji ≫ s.map.f j) ≫
          (mapHomologicalComplexObjIso φ₁ F).hom.f j :=
        (Category.assoc _ _ _).symm.trans (congrArg
          (fun f => f ≫ (mapHomologicalComplexObjIso φ₁ F).hom.f j)
          (F.map_comp _ _).symm)
      _ = F.map (s.left.f i ≫ inlX φ₁ i j hji +
          s.homotopy.hom i j ≫ inrX φ₁ j) ≫
            (mapHomologicalComplexObjIso φ₁ F).hom.f j :=
        congrArg (fun f => F.map f ≫ (mapHomologicalComplexObjIso φ₁ F).hom.f j)
          (s.inlX_map_f i j hji)
      _ = F.map (s.left.f i) ≫ inlX ((F.mapHomologicalComplex c).map φ₁) i j hji +
          F.map (s.homotopy.hom i j) ≫ inrX ((F.mapHomologicalComplex c).map φ₁) j := by
        rw [F.map_add]
        simp only [F.map_comp, Preadditive.add_comp, Category.assoc,
          coefficient_inlX_hom, coefficient_inrX_hom]
      _ = inlX ((F.mapHomologicalComplex c).map φ₀) i j hji ≫
          (s.mapCoefficients F).map.f j := by
        simpa only [mapCoefficients_left, mapCoefficients_hom] using
          (inlX_map_f (s.mapCoefficients F) i j hji).symm
      _ = (F.map (inlX φ₀ i j hji) ≫
          (mapHomologicalComplexObjIso φ₀ F).hom.f j) ≫ (s.mapCoefficients F).map.f j :=
        congrArg (fun f => f ≫ (s.mapCoefficients F).map.f j)
          (coefficient_inlX_hom (φ := φ₀) F i j hji).symm
      _ = _ := Category.assoc _ _ _
  · change F.map (inrX φ₀ j) ≫
        (F.map (s.map.f j) ≫ (mapHomologicalComplexObjIso φ₁ F).hom.f j) =
      F.map (inrX φ₀ j) ≫
        ((mapHomologicalComplexObjIso φ₀ F).hom.f j ≫ (s.mapCoefficients F).map.f j)
    calc
      _ = F.map (inrX φ₀ j ≫ s.map.f j) ≫
          (mapHomologicalComplexObjIso φ₁ F).hom.f j :=
        (Category.assoc _ _ _).symm.trans (congrArg
          (fun f => f ≫ (mapHomologicalComplexObjIso φ₁ F).hom.f j)
          (F.map_comp _ _).symm)
      _ = F.map (s.right.f j ≫ inrX φ₁ j) ≫
          (mapHomologicalComplexObjIso φ₁ F).hom.f j :=
        congrArg (fun f => F.map f ≫ (mapHomologicalComplexObjIso φ₁ F).hom.f j)
          (s.inrX_map_f j)
      _ = F.map (s.right.f j) ≫ inrX ((F.mapHomologicalComplex c).map φ₁) j := by
        simp only [F.map_comp, Category.assoc, coefficient_inrX_hom]
      _ = inrX ((F.mapHomologicalComplex c).map φ₀) j ≫
          (s.mapCoefficients F).map.f j := by
        simpa only [mapCoefficients_right] using
          (inrX_map_f (s.mapCoefficients F) j).symm
      _ = (F.map (inrX φ₀ j) ≫
          (mapHomologicalComplexObjIso φ₀ F).hom.f j) ≫ (s.mapCoefficients F).map.f j :=
        congrArg (fun f => f ≫ (s.mapCoefficients F).map.f j)
          (coefficient_inrX_hom (φ := φ₀) F j).symm
      _ = _ := Category.assoc _ _ _

/-- The same native comparison retains both original pasted maps and their transported correction. -/
lemma map_comp_coefficients [HasHomotopyCofiber φ₂]
    (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).map (s.map ≫ t.map) ≫
        (mapHomologicalComplexObjIso φ₂ F).hom =
      (mapHomologicalComplexObjIso φ₀ F).hom ≫
        (s.mapCoefficients F).map ≫ (t.mapCoefficients F).map := by
  rw [← map_comp s t, map_coefficients, mapCoefficients_comp, map_comp] <;> simp only [Category.assoc]

end HomologicalComplex.CofiberSquare.HomotopySquare
