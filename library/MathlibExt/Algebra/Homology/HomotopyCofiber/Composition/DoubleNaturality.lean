/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.Naturality

/-!
# Naturality of the double-cofiber deformation maps

A morphism of the two-arrow diagrams induces a commuting square of the
first cofiber maps. Its cofiber map is the map of the double cofibers.
The specified projections and sections are natural for this map, and
so are their homology isomorphisms. Naturality uses the actual diagram
components and the previously computed nullhomotopy components.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E A' B' E' : ChainComplex C ℤ}
variable (α : A ⟶ B) (β : B ⟶ E) (α' : A' ⟶ B') (β' : B' ⟶ E')
variable (a : ComposableArrows.mk₂ α β ⟶ ComposableArrows.mk₂ α' β')

/-- The first-map naturality equation gives the actual double-cofiber arrow square. -/
def doubleArrow : Arrow.mk (first α β) ⟶ Arrow.mk (first α' β') :=
  Arrow.homMk (leftMap α β α' β' a) (middleMap α β α' β' a)
    (first_naturality α β α' β' a)

/-- The double-cofiber map is induced by this computed arrow square. -/
def doubleMap : homotopyCofiber (first α β) ⟶ homotopyCofiber (first α' β') :=
  homotopyCofiber.mapArrowHom (first α β) (first α' β')
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (doubleArrow α β α' β' a)

/-- The double map retains the left cofiber map on its shifted inclusion. -/
@[reassoc] theorem inlX_doubleMap (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX (first α β) i j hji ≫ (doubleMap α β α' β' a).f j =
      (leftMap α β α' β' a).f i ≫
        homotopyCofiber.inlX (first α' β') i j hji := by
  simp [doubleMap, doubleArrow, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inlX_desc_f, homotopyCofiber.inrCompHomotopy_hom]

/-- The double map retains the middle cofiber map on its right inclusion. -/
@[reassoc] theorem inrX_doubleMap (i : ℤ) :
    homotopyCofiber.inrX (first α β) i ≫ (doubleMap α β α' β' a).f i =
      (middleMap α β α' β' a).f i ≫ homotopyCofiber.inrX (first α' β') i := by
  simp [doubleMap, doubleArrow, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inrX_desc_f]

/-- The projection is natural through the actual double and final cofiber maps. -/
@[reassoc] theorem projection_naturality :
    doubleMap α β α' β' a ≫ projection α' β' =
      projection α β ≫ rightMap α β α' β' a := by
  apply HomologicalComplex.hom_ext
  intro i
  have hp : (ComplexShape.down ℤ).Rel i (i - 1) := by
    simp [ComplexShape.down_Rel]
  apply homotopyCofiber.ext_from_X (first α β) (i - 1) i hp
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      ← Category.assoc, inlX_doubleMap, Category.assoc, inlX_projection,
      ← Category.assoc, inlX_projection]
    exact (homotopyComponent_naturality α β α' β' a (i - 1) i).symm
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      ← Category.assoc, inrX_doubleMap, Category.assoc, inrX_projection,
      ← Category.assoc, inrX_projection]
    exact congrArg (fun f => f.f i) (second_naturality α β α' β' a)

/-- The computed section is natural through the same two cofiber maps. -/
@[reassoc] theorem sectionMap_naturality :
    rightMap α β α' β' a ≫ sectionMap α' β' =
      sectionMap α β ≫ doubleMap α β α' β' a := by
  apply HomologicalComplex.hom_ext
  intro i
  have hp : (ComplexShape.down ℤ).Rel i (i - 1) := by
    simp [ComplexShape.down_Rel]
  apply homotopyCofiber.ext_from_X β (i - 1) i hp
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      ← Category.assoc, inlX_rightMap, Category.assoc, inlX_sectionMap,
      ← Category.assoc, inlX_sectionMap, Category.assoc, inlX_doubleMap,
      ← Category.assoc, inrX_leftMap, Category.assoc]
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      ← Category.assoc, inrX_rightMap, Category.assoc, inrX_sectionMap,
      ← Category.assoc, inrX_sectionMap, Category.assoc, inrX_doubleMap,
      ← Category.assoc, inrX_middleMap, Category.assoc]

/-- The forward double-cofiber homology charts are natural in each integer degree. -/
@[reassoc] theorem projectionHomologyIso_naturality (i : ℤ)
    [(homotopyCofiber (first α β)).HasHomology i] [(homotopyCofiber β).HasHomology i]
    [(homotopyCofiber (first α' β')).HasHomology i] [(homotopyCofiber β').HasHomology i] :
    homologyMap (doubleMap α β α' β' a) i ≫
      (projectionHomologyIso α' β' i).hom =
    (projectionHomologyIso α β i).hom ≫ homologyMap (rightMap α β α' β' a) i := by
  rw [projectionHomologyIso_hom, projectionHomologyIso_hom,
    ← homologyMap_comp, ← homologyMap_comp, projection_naturality]

/-- Their inverse charts are natural through the computed sections. -/
@[reassoc] theorem projectionHomologyIso_inv_naturality (i : ℤ)
    [(homotopyCofiber (first α β)).HasHomology i] [(homotopyCofiber β).HasHomology i]
    [(homotopyCofiber (first α' β')).HasHomology i] [(homotopyCofiber β').HasHomology i] :
    homologyMap (rightMap α β α' β' a) i ≫
      (projectionHomologyIso α' β' i).inv =
    (projectionHomologyIso α β i).inv ≫ homologyMap (doubleMap α β α' β' a) i := by
  rw [projectionHomologyIso_inv, projectionHomologyIso_inv,
    ← homologyMap_comp, ← homologyMap_comp, sectionMap_naturality]

end HomologicalComplex.CofiberComposition
