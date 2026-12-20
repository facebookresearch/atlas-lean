/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.Associator

/-!
# The cofiber faces of three composable maps

The four pairs (α,β), (α≫β,γ), (α,β≫γ) and (β,γ) give the four
composition triangles of the octahedral diagram. Their first and second
face maps commute through the actual cofiber associator. The central
face is the cofiber map of the original square (α,γ). Both routes retain
these original endpoint maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberOctahedral

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex.CofiberComposition

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E K : ChainComplex C ℤ}
variable (α : A ⟶ B) (β : B ⟶ E) (γ : E ⟶ K)

/-- The first face retains the composite of the two final chain maps. -/
theorem first_face :
    first α β ≫ first (α ≫ β) γ ≫ (associatorIso α β γ).hom = first α (β ≫ γ) := by
  unfold first associatorIso homotopyCofiber.mapArrowIso
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext <;> simp [firstSquare, associatorArrowIso]

/-- The final face retains the composite of the two initial chain maps. -/
theorem second_face :
    (associatorIso α β γ).hom ≫ second α (β ≫ γ) ≫ second β γ = second (α ≫ β) γ := by
  unfold second associatorIso homotopyCofiber.mapArrowIso
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext <;> simp [secondSquare, associatorArrowIso]

/-- The central square is obtained from the original outer chain maps and associativity. -/
def centralArrow : Arrow.mk (α ≫ β) ⟶ Arrow.mk (β ≫ γ) :=
  Arrow.homMk α γ (Category.assoc α β γ).symm

/-- The central cofiber map is the native map of that actual square. -/
def centralMap : homotopyCofiber (α ≫ β) ⟶ homotopyCofiber (β ≫ γ) :=
  homotopyCofiber.mapArrowHom (α ≫ β) (β ≫ γ)
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (centralArrow α β γ)

/-- The upper central route gives the map of the actual square (α,γ). -/
theorem central_upper :
    first (α ≫ β) γ ≫ (associatorIso α β γ).hom ≫ second α (β ≫ γ) =
      centralMap α β γ := by
  unfold first second associatorIso centralMap homotopyCofiber.mapArrowIso
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext <;> simp [firstSquare, secondSquare, associatorArrowIso, centralArrow]

/-- The lower central route gives the same original square. -/
theorem central_lower : second α β ≫ first β γ = centralMap α β γ := by
  unfold first second centralMap
  rw [← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext <;> simp [firstSquare, secondSquare, centralArrow]

/-- The central face therefore commutes without an additional square premise. -/
theorem central_face :
    first (α ≫ β) γ ≫ (associatorIso α β γ).hom ≫ second α (β ≫ γ) =
      second α β ≫ first β γ := by
  rw [central_upper, central_lower]

/-- The central map retains α on the shifted original source. -/
@[reassoc] theorem inlX_centralMap (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX (α ≫ β) i j hji ≫ (centralMap α β γ).f j =
      α.f i ≫ homotopyCofiber.inlX (β ≫ γ) i j hji := by
  simp [centralMap, centralArrow, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inlX_desc_f, homotopyCofiber.inrCompHomotopy_hom]

/-- The same map retains γ on the final original target. -/
@[reassoc] theorem inrX_centralMap (i : ℤ) :
    homotopyCofiber.inrX (α ≫ β) i ≫ (centralMap α β γ).f i =
      γ.f i ≫ homotopyCofiber.inrX (β ≫ γ) i := by
  simp [centralMap, centralArrow, homotopyCofiber.mapArrowHom,
    homotopyCofiber.inrX_desc_f]

end HomologicalComplex.CofiberOctahedral
