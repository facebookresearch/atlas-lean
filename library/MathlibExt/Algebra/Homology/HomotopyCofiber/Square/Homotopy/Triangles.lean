/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.MappingCone
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Functor

/-!
# Pasting kernels for the original native cone triangles

The original filled cofiber map retains the native triangle's second square
and its third square with the original negative-fst shift convention. Native
mapping-cone maps respect the chosen vertical pasting. The three original
components of the native quotient-triangle map retain that same composition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberSquare.HomotopySquare

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {A₀ B₀ A₁ B₁ A₂ B₂ : CochainComplex C ℤ}
  {φ₀ : A₀ ⟶ B₀} {φ₁ : A₁ ⟶ B₁} {φ₂ : A₂ ⟶ B₂}

/-- The original filled cofiber map retains the native triangle's second square. -/
lemma native_triangle_comm₂ (s : HomotopySquare φ₀ φ₁) :
    CochainComplex.mappingCone.inr φ₀ ≫ s.map =
      s.right ≫ CochainComplex.mappingCone.inr φ₁ := inr_map s

/-- The original filled cofiber map retains the third square of the native negative-fst triangle. -/
lemma native_triangle_comm₃ (s : HomotopySquare φ₀ φ₁) :
    s.map ≫ (CochainComplex.mappingCone.triangle φ₁).mor₃ =
      (CochainComplex.mappingCone.triangle φ₀).mor₃ ≫ s.left⟦1⟧' := by
  calc
    _ = CochainComplex.mappingCone.mapOfHomotopy s.homotopy ≫
        (CochainComplex.mappingCone.triangle φ₁).mor₃ :=
      congrArg (fun f => f ≫ (CochainComplex.mappingCone.triangle φ₁).mor₃)
        (map_eq_mapOfHomotopy s)
    _ = _ := CochainComplex.mappingCone.triangleMapOfHomotopy_comm₃ s.homotopy

/-- Native mapping-cone maps retain the original chosen vertical pasting of homotopies. -/
lemma native_mapOfHomotopy_comp (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) :
    CochainComplex.mappingCone.mapOfHomotopy (s.comp t).homotopy =
      CochainComplex.mappingCone.mapOfHomotopy s.homotopy ≫
        CochainComplex.mappingCone.mapOfHomotopy t.homotopy := by
  calc
    _ = (s.comp t).map := (map_eq_mapOfHomotopy (s.comp t)).symm
    _ = s.map ≫ t.map := map_comp s t
    _ = _ := congrArg₂ (fun f g => f ≫ g) (map_eq_mapOfHomotopy s) (map_eq_mapOfHomotopy t)

/-- The original native mapping-cone map of the identity fill is the actual cone identity. -/
lemma native_mapOfHomotopy_id :
    CochainComplex.mappingCone.mapOfHomotopy (id φ₀).homotopy =
      𝟙 (CochainComplex.mappingCone φ₀) := by
  calc
    _ = (id φ₀).map := (map_eq_mapOfHomotopy (id φ₀)).symm
    _ = _ := map_id

/-- The first original component of the native quotient-triangle map retains source-map pasting. -/
lemma native_triangleh_pasting_hom₁ (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) :
    (CochainComplex.mappingCone.trianglehMapOfHomotopy (s.comp t).homotopy).hom₁ =
      (CochainComplex.mappingCone.trianglehMapOfHomotopy s.homotopy).hom₁ ≫
        (CochainComplex.mappingCone.trianglehMapOfHomotopy t.homotopy).hom₁ := by
  change (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (s.left ≫ t.left) =
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map s.left ≫
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map t.left
  exact (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _

/-- The second original component of the native quotient-triangle map retains target-map pasting. -/
lemma native_triangleh_pasting_hom₂ (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) :
    (CochainComplex.mappingCone.trianglehMapOfHomotopy (s.comp t).homotopy).hom₂ =
      (CochainComplex.mappingCone.trianglehMapOfHomotopy s.homotopy).hom₂ ≫
        (CochainComplex.mappingCone.trianglehMapOfHomotopy t.homotopy).hom₂ := by
  change (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (s.right ≫ t.right) =
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map s.right ≫
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map t.right
  exact (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _

/-- The third original component retains pasting of the actual native mapping-cone maps. -/
lemma native_triangleh_pasting_hom₃ (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) :
    (CochainComplex.mappingCone.trianglehMapOfHomotopy (s.comp t).homotopy).hom₃ =
      (CochainComplex.mappingCone.trianglehMapOfHomotopy s.homotopy).hom₃ ≫
        (CochainComplex.mappingCone.trianglehMapOfHomotopy t.homotopy).hom₃ := by
  change (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
      (CochainComplex.mappingCone.mapOfHomotopy (s.comp t).homotopy) =
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (CochainComplex.mappingCone.mapOfHomotopy s.homotopy) ≫
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (CochainComplex.mappingCone.mapOfHomotopy t.homotopy)
  exact (congrArg (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
    (native_mapOfHomotopy_comp s t)).trans
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _)

end HomologicalComplex.CofiberSquare.HomotopySquare
