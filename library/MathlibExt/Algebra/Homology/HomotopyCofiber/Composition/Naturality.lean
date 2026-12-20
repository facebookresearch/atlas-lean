/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.HomotopyEquivalence
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Naturality of the cofiber-composition maps and nullhomotopy

A morphism between two composable-arrow diagrams supplies its three
components and their two adjacent naturality equations. These give the
three cofiber maps for the source map, composite map and target map.
They respect the first and second composition maps. The explicit
nullhomotopy also respects this diagram, degree by degree, through the
actual intermediate component of the diagram morphism.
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

/-- The source-arrow square uses the two first components of the diagram morphism. -/
def leftArrow : Arrow.mk α ⟶ Arrow.mk α' :=
  Arrow.homMk (a.app 0) (a.app 1) (by
    have h := a.naturality (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    exact h.symm)

/-- The composite-arrow square uses the first and final components. -/
def middleArrow : Arrow.mk (α ≫ β) ⟶ Arrow.mk (α' ≫ β') :=
  Arrow.homMk (a.app 0) (a.app 2) (by
    have h := a.naturality (homOfLE (by decide : (0 : Fin 3) ≤ 2))
    exact h.symm)

/-- The target-arrow square uses the two final components. -/
def rightArrow : Arrow.mk β ⟶ Arrow.mk β' :=
  Arrow.homMk (a.app 1) (a.app 2) (by
    have h := a.naturality (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    exact h.symm)

/-- The actual source-arrow square induces its cofiber map. -/
def leftMap : homotopyCofiber α ⟶ homotopyCofiber α' :=
  homotopyCofiber.mapArrowHom α α'
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (leftArrow α β α' β' a)

/-- The actual composite-arrow square induces its cofiber map. -/
def middleMap : homotopyCofiber (α ≫ β) ⟶ homotopyCofiber (α' ≫ β') :=
  homotopyCofiber.mapArrowHom (α ≫ β) (α' ≫ β')
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (middleArrow α β α' β' a)

/-- The actual target-arrow square induces its cofiber map. -/
def rightMap : homotopyCofiber β ⟶ homotopyCofiber β' :=
  homotopyCofiber.mapArrowHom β β'
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (rightArrow α β α' β' a)

/-- The distinguished first square commutes with the actual diagram morphism. -/
theorem firstSquare_naturality :
    leftArrow α β α' β' a ≫ firstSquare α' β' =
      firstSquare α β ≫ middleArrow α β α' β' a := by
  apply Arrow.hom_ext
  · simp [leftArrow, middleArrow, firstSquare]
  · have h := a.naturality (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    simpa [leftArrow, middleArrow, firstSquare] using h.symm

/-- The distinguished second square commutes with the same diagram morphism. -/
theorem secondSquare_naturality :
    middleArrow α β α' β' a ≫ secondSquare α' β' =
      secondSquare α β ≫ rightArrow α β α' β' a := by
  apply Arrow.hom_ext
  · have h := a.naturality (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    simpa [middleArrow, rightArrow, secondSquare] using h.symm
  · simp [middleArrow, rightArrow, secondSquare]

/-- The first composition map is natural in the whole two-arrow diagram. -/
@[reassoc] theorem first_naturality :
    leftMap α β α' β' a ≫ first α' β' = first α β ≫ middleMap α β α' β' a := by
  unfold leftMap middleMap first
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp,
    firstSquare_naturality]

/-- The second composition map is natural in the same diagram. -/
@[reassoc] theorem second_naturality :
    middleMap α β α' β' a ≫ second α' β' = second α β ≫ rightMap α β α' β' a := by
  unfold middleMap rightMap second
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp,
    secondSquare_naturality]

/-- The left cofiber map retains the actual source component on its shifted inclusion. -/
@[reassoc] theorem inlX_leftMap (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX α i j hji ≫ (leftMap α β α' β' a).f j =
      (a.app 0).f i ≫ homotopyCofiber.inlX α' i j hji := by
  simp [leftMap, leftArrow, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inlX_desc_f, homotopyCofiber.inrCompHomotopy_hom]

/-- The left cofiber map retains the actual intermediate component on the right inclusion. -/
@[reassoc] theorem inrX_leftMap (i : ℤ) :
    homotopyCofiber.inrX α i ≫ (leftMap α β α' β' a).f i =
      (a.app 1).f i ≫ homotopyCofiber.inrX α' i := by
  simp [leftMap, leftArrow, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inrX_desc_f]

/-- The right cofiber map retains that same intermediate component on its shifted inclusion. -/
@[reassoc] theorem inlX_rightMap (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX β i j hji ≫ (rightMap α β α' β' a).f j =
      (a.app 1).f i ≫ homotopyCofiber.inlX β' i j hji := by
  simp [rightMap, rightArrow, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inlX_desc_f, homotopyCofiber.inrCompHomotopy_hom]

/-- The intermediate projection commutes with the left cofiber map. -/
@[reassoc] theorem leftMap_sndX (i : ℤ) :
    (leftMap α β α' β' a).f i ≫ homotopyCofiber.sndX α' i =
      homotopyCofiber.sndX α i ≫ (a.app 1).f i := by
  have hp : (ComplexShape.down ℤ).Rel i (i - 1) := by
    simp [ComplexShape.down_Rel]
  apply homotopyCofiber.ext_from_X α (i - 1) i hp
  · rw [← Category.assoc, inlX_leftMap, Category.assoc,
      homotopyCofiber.inlX_sndX, Limits.comp_zero,
      ← Category.assoc, homotopyCofiber.inlX_sndX, Limits.zero_comp]
  · rw [← Category.assoc, inrX_leftMap, Category.assoc,
      homotopyCofiber.inrX_sndX, Category.comp_id,
      ← Category.assoc, homotopyCofiber.inrX_sndX, Category.id_comp]

/-- The constructive nullhomotopy is natural through the actual intermediate component. -/
@[reassoc] theorem homotopyComponent_naturality (i j : ℤ) :
    homotopyComponent α β i j ≫ (rightMap α β α' β' a).f j =
      (leftMap α β α' β' a).f i ≫ homotopyComponent α' β' i j := by
  by_cases hji : (ComplexShape.down ℤ).Rel j i
  · rw [homotopyComponent_adjacent _ _ _ _ hji,
      homotopyComponent_adjacent _ _ _ _ hji,
      Category.assoc, inlX_rightMap, ← Category.assoc,
      ← leftMap_sndX, Category.assoc]
  · rw [homotopyComponent_zero _ _ _ _ hji,
      homotopyComponent_zero _ _ _ _ hji, Limits.zero_comp, Limits.comp_zero]

/-- The composite cofiber map retains the final component on its right inclusion. -/
@[reassoc] theorem inrX_middleMap (i : ℤ) :
    homotopyCofiber.inrX (α ≫ β) i ≫ (middleMap α β α' β' a).f i =
      (a.app 2).f i ≫ homotopyCofiber.inrX (α' ≫ β') i := by
  simp [middleMap, middleArrow, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inrX_desc_f]

/-- The final cofiber map retains the same final component on its right inclusion. -/
@[reassoc] theorem inrX_rightMap (i : ℤ) :
    homotopyCofiber.inrX β i ≫ (rightMap α β α' β' a).f i =
      (a.app 2).f i ≫ homotopyCofiber.inrX β' i := by
  simp [rightMap, rightArrow, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inrX_desc_f]

end HomologicalComplex.CofiberComposition
