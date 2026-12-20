/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Cofiber maps of two composable chain maps

For chain maps α : A ⟶ B and β : B ⟶ E, the two commuting squares
(id, β) and (α, id) give maps from the cofiber of α to the cofiber of
α ≫ β and then to the cofiber of β. Their composite is the cofiber map
of the square (α, β). The four component characteristics below retain
both the source and target of each of the two chain maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E)

/-- Postcomposing the chain map gives the square with identity source component. -/
def firstSquare : Arrow.mk α ⟶ Arrow.mk (α ≫ β) :=
  Arrow.homMk (𝟙 A) β (by simp)

/-- Precomposing the second chain map gives the square with identity target component. -/
def secondSquare : Arrow.mk (α ≫ β) ⟶ Arrow.mk β :=
  Arrow.homMk α (𝟙 E) (by simp)

/-- The two chain maps themselves form their diagonal commuting square. -/
def compositeSquare : Arrow.mk α ⟶ Arrow.mk β :=
  Arrow.homMk α β rfl

/-- The two distinguished arrow squares compose to their diagonal square. -/
theorem firstSquare_comp_secondSquare :
    firstSquare α β ≫ secondSquare α β = compositeSquare α β := by
  ext <;> simp [firstSquare, secondSquare, compositeSquare]

/-- The first cofiber map is induced by postcomposition with β. -/
def first : homotopyCofiber α ⟶ homotopyCofiber (α ≫ β) :=
  homotopyCofiber.mapArrowHom α (α ≫ β)
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (firstSquare α β)

/-- The second cofiber map is induced by precomposition with α. -/
def second : homotopyCofiber (α ≫ β) ⟶ homotopyCofiber β :=
  homotopyCofiber.mapArrowHom (α ≫ β) β
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (secondSquare α β)

/-- The diagonal cofiber map retains α on the shifted source and β on the target. -/
def composite : homotopyCofiber α ⟶ homotopyCofiber β :=
  homotopyCofiber.mapArrowHom α β
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (compositeSquare α β)

/-- The two cofiber maps compose to the map of the diagonal square. -/
theorem first_comp_second : first α β ≫ second α β = composite α β := by
  unfold first second composite
  rw [← homotopyCofiber.mapArrowHom_comp, firstSquare_comp_secondSquare]

/-- The first map is the identity on the shifted source summand. -/
@[reassoc] theorem inlX_first (i j : ℤ) (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX α i j hji ≫ (first α β).f j =
      homotopyCofiber.inlX (α ≫ β) i j hji := by
  simp [first, firstSquare, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inlX_desc_f, homotopyCofiber.inrCompHomotopy_hom]

/-- The first map retains β on the target summand. -/
@[reassoc] theorem inrX_first (i : ℤ) :
    homotopyCofiber.inrX α i ≫ (first α β).f i =
      β.f i ≫ homotopyCofiber.inrX (α ≫ β) i := by
  simp [first, firstSquare, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inrX_desc_f]

/-- The second map retains α on the shifted source summand. -/
@[reassoc] theorem inlX_second (i j : ℤ) (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX (α ≫ β) i j hji ≫ (second α β).f j =
      α.f i ≫ homotopyCofiber.inlX β i j hji := by
  simp [second, secondSquare, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inlX_desc_f, homotopyCofiber.inrCompHomotopy_hom]

/-- The second map is the identity on the target summand. -/
@[reassoc] theorem inrX_second (i : ℤ) :
    homotopyCofiber.inrX (α ≫ β) i ≫ (second α β).f i =
      homotopyCofiber.inrX β i := by
  simp [second, secondSquare, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inrX_desc_f]

/-- The diagonal map retains α on the shifted source summand. -/
@[reassoc] theorem inlX_composite (i j : ℤ) (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX α i j hji ≫ (composite α β).f j =
      α.f i ≫ homotopyCofiber.inlX β i j hji := by
  rw [← first_comp_second, HomologicalComplex.comp_f, ← Category.assoc,
    inlX_first, inlX_second]

/-- The diagonal map retains β on the target summand. -/
@[reassoc] theorem inrX_composite (i : ℤ) :
    homotopyCofiber.inrX α i ≫ (composite α β).f i =
      β.f i ≫ homotopyCofiber.inrX β i := by
  rw [← first_comp_second, HomologicalComplex.comp_f, ← Category.assoc,
    inrX_first, Category.assoc, inrX_second]

/-- The target inclusion commutes with the first cofiber map. -/
@[reassoc] theorem inr_first :
    homotopyCofiber.inr α ≫ first α β = β ≫ homotopyCofiber.inr (α ≫ β) := by
  ext i
  exact inrX_first α β i

/-- The target inclusion commutes with the second cofiber map. -/
@[reassoc] theorem inr_second :
    homotopyCofiber.inr (α ≫ β) ≫ second α β = homotopyCofiber.inr β := by
  ext i
  exact inrX_second α β i

end HomologicalComplex.CofiberComposition
