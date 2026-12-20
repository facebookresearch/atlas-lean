/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.HomologyFaces
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Naturality of the octahedral cofiber faces

A morphism of three-arrow diagrams gives four original chain maps and
all adjacent naturality equations. Its interval squares induce the
cofiber maps for each single arrow, pair and triple. The original
face maps and cofiber associator commute with these actual maps.
The naturality of the diagram morphism computes all of these squares.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberOctahedral

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex.CofiberComposition

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E K A' B' E' K' : ChainComplex C ℤ}
variable (α : A ⟶ B) (β : B ⟶ E) (γ : E ⟶ K)
variable (α' : A' ⟶ B') (β' : B' ⟶ E') (γ' : E' ⟶ K')
variable (a : ComposableArrows.mk₃ α β γ ⟶ ComposableArrows.mk₃ α' β' γ')

/-- The first interval square uses the first two original diagram components. -/
def firstArrow : Arrow.mk α ⟶ Arrow.mk α' :=
  Arrow.homMk (a.app 0) (a.app 1) (by
    exact (a.naturality (homOfLE (by decide : (0 : Fin 4) ≤ 1))).symm)

/-- The initial pair square uses the first and third original components. -/
def initialPairArrow : Arrow.mk (α ≫ β) ⟶ Arrow.mk (α' ≫ β') :=
  Arrow.homMk (a.app 0) (a.app 2) (by
    exact (a.naturality (homOfLE (by decide : (0 : Fin 4) ≤ 2))).symm)

/-- The final pair square uses the second and final original components. -/
def finalPairArrow : Arrow.mk (β ≫ γ) ⟶ Arrow.mk (β' ≫ γ') :=
  Arrow.homMk (a.app 1) (a.app 3) (by
    exact (a.naturality (homOfLE (by decide : (1 : Fin 4) ≤ 3))).symm)

/-- The last-arrow square uses the two final original components. -/
def lastArrow : Arrow.mk γ ⟶ Arrow.mk γ' :=
  Arrow.homMk (a.app 2) (a.app 3) (by
    exact (a.naturality (homOfLE (by decide : (2 : Fin 4) ≤ 3))).symm)

/-- The left-bracketed triple square uses the outer original diagram components. -/
def leftTripleArrow : Arrow.mk ((α ≫ β) ≫ γ) ⟶ Arrow.mk ((α' ≫ β') ≫ γ') :=
  Arrow.homMk (a.app 0) (a.app 3) (by
    simpa only [Category.assoc] using
      (a.naturality (homOfLE (by decide : (0 : Fin 4) ≤ 3))).symm)

/-- The right-bracketed triple square uses the same outer components. -/
def rightTripleArrow : Arrow.mk (α ≫ (β ≫ γ)) ⟶ Arrow.mk (α' ≫ (β' ≫ γ')) :=
  Arrow.homMk (a.app 0) (a.app 3) (by
    simpa only [Category.assoc] using
      (a.naturality (homOfLE (by decide : (0 : Fin 4) ≤ 3))).symm)

/-- The original first-interval square gives its native cofiber map. -/
def firstMap : homotopyCofiber α ⟶ homotopyCofiber α' :=
  homotopyCofiber.mapArrowHom α α'
    (fun j => ⟨j+1, by simp [ComplexShape.down_Rel]⟩)
    (firstArrow α β γ α' β' γ' a)

/-- The original initial-pair square gives its native cofiber map. -/
def initialPairMap : homotopyCofiber (α ≫ β) ⟶ homotopyCofiber (α' ≫ β') :=
  homotopyCofiber.mapArrowHom (α ≫ β) (α' ≫ β')
    (fun j => ⟨j+1, by simp [ComplexShape.down_Rel]⟩)
    (initialPairArrow α β γ α' β' γ' a)

/-- The original final-pair square gives its native cofiber map. -/
def finalPairMap : homotopyCofiber (β ≫ γ) ⟶ homotopyCofiber (β' ≫ γ') :=
  homotopyCofiber.mapArrowHom (β ≫ γ) (β' ≫ γ')
    (fun j => ⟨j+1, by simp [ComplexShape.down_Rel]⟩)
    (finalPairArrow α β γ α' β' γ' a)

/-- The original final-arrow square gives its native cofiber map. -/
def lastMap : homotopyCofiber γ ⟶ homotopyCofiber γ' :=
  homotopyCofiber.mapArrowHom γ γ'
    (fun j => ⟨j+1, by simp [ComplexShape.down_Rel]⟩)
    (lastArrow α β γ α' β' γ' a)

/-- The actual left-bracketed triple square gives its cofiber map. -/
def leftTripleMap : homotopyCofiber ((α ≫ β) ≫ γ) ⟶
    homotopyCofiber ((α' ≫ β') ≫ γ') :=
  homotopyCofiber.mapArrowHom ((α ≫ β) ≫ γ) ((α' ≫ β') ≫ γ')
    (fun j => ⟨j+1, by simp [ComplexShape.down_Rel]⟩)
    (leftTripleArrow α β γ α' β' γ' a)

/-- The actual right-bracketed triple square gives its cofiber map. -/
def rightTripleMap : homotopyCofiber (α ≫ (β ≫ γ)) ⟶
    homotopyCofiber (α' ≫ (β' ≫ γ')) :=
  homotopyCofiber.mapArrowHom (α ≫ (β ≫ γ)) (α' ≫ (β' ≫ γ'))
    (fun j => ⟨j+1, by simp [ComplexShape.down_Rel]⟩)
    (rightTripleArrow α β γ α' β' γ' a)

/-- The actual associator is natural in the original three-arrow diagram. -/
@[reassoc] theorem associator_naturality :
    leftTripleMap α β γ α' β' γ' a ≫ (associatorIso α' β' γ').hom =
      (associatorIso α β γ).hom ≫ rightTripleMap α β γ α' β' γ' a := by
  unfold leftTripleMap rightTripleMap associatorIso homotopyCofiber.mapArrowIso
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext <;> simp [leftTripleArrow, rightTripleArrow, associatorArrowIso]

/-- The initial first face is natural in the actual diagram morphism. -/
@[reassoc] theorem initial_first_naturality :
    firstMap α β γ α' β' γ' a ≫ first α' β' =
      first α β ≫ initialPairMap α β γ α' β' γ' a := by
  unfold firstMap initialPairMap first
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext
  · simp [firstArrow, initialPairArrow, firstSquare]
  · have h := a.naturality (homOfLE (by decide : (1 : Fin 4) ≤ 2))
    simpa [firstArrow, initialPairArrow, firstSquare] using h.symm

/-- The outer first face is natural in the actual three-arrow diagram. -/
@[reassoc] theorem outer_first_naturality :
    initialPairMap α β γ α' β' γ' a ≫ first (α' ≫ β') γ' =
      first (α ≫ β) γ ≫ leftTripleMap α β γ α' β' γ' a := by
  unfold initialPairMap leftTripleMap first
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext
  · simp [initialPairArrow, leftTripleArrow, firstSquare]
  · have h := a.naturality (homOfLE (by decide : (2 : Fin 4) ≤ 3))
    simpa [initialPairArrow, leftTripleArrow, firstSquare] using h.symm

/-- The outer second face is natural in the same original diagram morphism. -/
@[reassoc] theorem outer_second_naturality :
    leftTripleMap α β γ α' β' γ' a ≫ second (α' ≫ β') γ' =
      second (α ≫ β) γ ≫ lastMap α β γ α' β' γ' a := by
  unfold leftTripleMap lastMap second
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext
  · have h := a.naturality (homOfLE (by decide : (0 : Fin 4) ≤ 2))
    simpa [leftTripleArrow, lastArrow, secondSquare] using h.symm
  · simp [leftTripleArrow, lastArrow, secondSquare]

/-- The middle interval square uses the two middle original diagram components. -/
def middleArrow : Arrow.mk β ⟶ Arrow.mk β' :=
  Arrow.homMk (a.app 1) (a.app 2) (by
    exact (a.naturality (homOfLE (by decide : (1 : Fin 4) ≤ 2))).symm)

/-- The middle interval gives its actual native cofiber map. -/
def middleMap : homotopyCofiber β ⟶ homotopyCofiber β' :=
  homotopyCofiber.mapArrowHom β β'
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
    (middleArrow α β γ α' β' γ' a)

/-- The initial second face is natural in the original three-arrow diagram. -/
@[reassoc] theorem initial_second_naturality :
    initialPairMap α β γ α' β' γ' a ≫ second α' β' =
      second α β ≫ middleMap α β γ α' β' γ' a := by
  unfold initialPairMap middleMap second
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext
  · have h := a.naturality (homOfLE (by decide : (0 : Fin 4) ≤ 1))
    simpa [initialPairArrow, middleArrow, secondSquare] using h.symm
  · simp [initialPairArrow, middleArrow, secondSquare]

/-- The final first face is natural in the original three-arrow diagram. -/
@[reassoc] theorem final_first_naturality :
    middleMap α β γ α' β' γ' a ≫ first β' γ' =
      first β γ ≫ finalPairMap α β γ α' β' γ' a := by
  unfold middleMap finalPairMap first
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext
  · simp [middleArrow, finalPairArrow, firstSquare]
  · have h := a.naturality (homOfLE (by decide : (2 : Fin 4) ≤ 3))
    simpa [middleArrow, finalPairArrow, firstSquare] using h.symm

/-- The final second face is natural in the same actual diagram morphism. -/
@[reassoc] theorem final_second_naturality :
    finalPairMap α β γ α' β' γ' a ≫ second β' γ' =
      second β γ ≫ lastMap α β γ α' β' γ' a := by
  unfold finalPairMap lastMap second
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext
  · have h := a.naturality (homOfLE (by decide : (1 : Fin 4) ≤ 2))
    simpa [finalPairArrow, lastArrow, secondSquare] using h.symm
  · simp [finalPairArrow, lastArrow, secondSquare]

/-- The direct first face is natural along the original final-pair interval. -/
@[reassoc] theorem direct_first_naturality :
    firstMap α β γ α' β' γ' a ≫ first α' (β' ≫ γ') =
      first α (β ≫ γ) ≫ rightTripleMap α β γ α' β' γ' a := by
  unfold firstMap rightTripleMap first
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext
  · simp [firstArrow, rightTripleArrow, firstSquare]
  · have h := a.naturality (homOfLE (by decide : (1 : Fin 4) ≤ 3))
    simpa [firstArrow, rightTripleArrow, firstSquare, Category.assoc] using h.symm

/-- The direct second face is natural along the original outer interval. -/
@[reassoc] theorem direct_second_naturality :
    rightTripleMap α β γ α' β' γ' a ≫ second α' (β' ≫ γ') =
      second α (β ≫ γ) ≫ finalPairMap α β γ α' β' γ' a := by
  unfold rightTripleMap finalPairMap second
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext
  · have h := a.naturality (homOfLE (by decide : (0 : Fin 4) ≤ 1))
    simpa [rightTripleArrow, finalPairArrow, secondSquare] using h.symm
  · simp [rightTripleArrow, finalPairArrow, secondSquare]

/-- Both routes through the actual central square are natural in the original diagram. -/
@[reassoc] theorem central_naturality :
    initialPairMap α β γ α' β' γ' a ≫ centralMap α' β' γ' =
      centralMap α β γ ≫ finalPairMap α β γ α' β' γ' a := by
  unfold initialPairMap finalPairMap centralMap
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext
  · have h := a.naturality (homOfLE (by decide : (0 : Fin 4) ≤ 1))
    simpa [initialPairArrow, finalPairArrow, centralArrow] using h.symm
  · have h := a.naturality (homOfLE (by decide : (2 : Fin 4) ≤ 3))
    simpa [initialPairArrow, finalPairArrow, centralArrow] using h.symm

/-- The original outer span is natural through its three constructed face maps. -/
@[reassoc] theorem outerSpan_naturality :
    firstMap α β γ α' β' γ' a ≫ outerSpan α' β' γ' =
      outerSpan α β γ ≫ lastMap α β γ α' β' γ' a := by
  calc
    _ = (firstMap α β γ α' β' γ' a ≫ first α' β') ≫
        first (α' ≫ β') γ' ≫ second (α' ≫ β') γ' := by
      simp only [outerSpan, Category.assoc]
    _ = first α β ≫ (initialPairMap α β γ α' β' γ' a ≫ first (α' ≫ β') γ') ≫
        second (α' ≫ β') γ' := by
      rw [initial_first_naturality]
      simp only [Category.assoc]
    _ = first α β ≫ first (α ≫ β) γ ≫
        (leftTripleMap α β γ α' β' γ' a ≫ second (α' ≫ β') γ') := by
      rw [outer_first_naturality]
      simp only [Category.assoc]
    _ = _ := by
      rw [outer_second_naturality]
      simp only [outerSpan, Category.assoc]

end HomologicalComplex.CofiberOctahedral
