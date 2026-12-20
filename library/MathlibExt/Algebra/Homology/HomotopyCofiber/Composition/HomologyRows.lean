/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.HomotopyEquivalence
public import MathlibExt.Algebra.Homology.HomotopyCofiberConnecting
public import MathlibExt.Algebra.Homology.HomotopyCofiberShiftHomology

/-!
# The local homology rows of a cofiber composition

The double-cofiber section followed by the cofiber projection defines
H(cofiber β)_i ⟶ H(cofiber α)_(i-1). Together with the first and second
cofiber maps, it gives the three consecutive local homology rows of the
composition triangle. Their zero-composition identities use the actual
nullhomotopy and deformation and the signed cofiber connecting map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B E : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E)

/-- The composition boundary uses the actual section and the signed-shift homology chart. -/
def boundary (i : ℤ) :
    (homotopyCofiber β).homology i ⟶ (homotopyCofiber α).homology (i - 1) :=
  homologyMap (sectionMap α β) i ≫ homologyMap (cofiberProjection (first α β)) i ≫
    (cofiberShiftHomologyIso (homotopyCofiber α) i).hom

/-- The boundary retains the section's cofiber projection value. -/
@[reassoc] theorem projectionHomologyIso_boundary (i : ℤ) :
    (projectionHomologyIso α β i).hom ≫ boundary α β i =
      homologyMap (cofiberProjection (first α β)) i ≫
        (cofiberShiftHomologyIso (homotopyCofiber α) i).hom := by
  unfold boundary
  change (projectionHomologyIso α β i).hom ≫
    (projectionHomologyIso α β i).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]

/-- The second cofiber map composes to zero with the boundary. -/
theorem second_boundary_zero (i : ℤ) :
    homologyMap (second α β) i ≫ boundary α β i = 0 := by
  calc
    _ = homologyMap (homotopyCofiber.inr (first α β)) i ≫
        (projectionHomologyIso α β i).hom ≫ boundary α β i := by
      rw [projectionHomologyIso_hom, ← Category.assoc, ← homologyMap_comp, inr_projection]
    _ = homologyMap (homotopyCofiber.inr (first α β)) i ≫
        homologyMap (cofiberProjection (first α β)) i ≫
          (cofiberShiftHomologyIso (homotopyCofiber α) i).hom := by
      rw [projectionHomologyIso_boundary]
    _ = 0 := by
      rw [← Category.assoc, ← homologyMap_comp]
      have hz : homotopyCofiber.inr (first α β) ≫
          cofiberProjection (first α β) = 0 := (cofiberSequence (first α β)).zero
      rw [hz, homologyMap_zero, Limits.zero_comp]

/-- The boundary composes to zero with the first map in the predecessor degree. -/
theorem boundary_first_zero (i : ℤ) :
    boundary α β i ≫ homologyMap (first α β) (i - 1) = 0 := by
  have hrel : (ComplexShape.down ℤ).Rel i (i - 1) := by
    simp [ComplexShape.down_Rel]
  calc
    _ = homologyMap (sectionMap α β) i ≫
        homologyMap (cofiberProjection (first α β)) i ≫
          (cofiberSequence_shortExact (first α β)).δ i (i - 1) hrel := by
      unfold boundary
      rw [Category.assoc, Category.assoc, ← cofiberSequence_δ (first α β) i]
    _ = 0 := by
      rw [(cofiberSequence_shortExact (first α β)).comp_δ i (i - 1) hrel,
        Limits.comp_zero]

/-- The first two homology maps give the left local row in the predecessor degree. -/
def leftRow (i : ℤ) : ShortComplex C :=
  .mk (homologyMap (first α β) (i - 1)) (homologyMap (second α β) (i - 1))
    (first_second_homology_zero α β (i - 1))

/-- The second homology map and boundary give the middle local row. -/
def middleRow (i : ℤ) : ShortComplex C :=
  .mk (homologyMap (second α β) i) (boundary α β i) (second_boundary_zero α β i)

/-- The boundary and predecessor first map give the right local row. -/
def rightRow (i : ℤ) : ShortComplex C :=
  .mk (boundary α β i) (homologyMap (first α β) (i - 1)) (boundary_first_zero α β i)

/-- The first local row uses the original cofiber homology objects. -/
@[simp] theorem leftRow_objects (i : ℤ) :
    (leftRow α β i).X₁ = (homotopyCofiber α).homology (i - 1) ∧
    (leftRow α β i).X₂ = (homotopyCofiber (α ≫ β)).homology (i - 1) ∧
    (leftRow α β i).X₃ = (homotopyCofiber β).homology (i - 1) := ⟨rfl, rfl, rfl⟩

/-- The middle local row retains the actual degree and its predecessor. -/
@[simp] theorem middleRow_objects (i : ℤ) :
    (middleRow α β i).X₁ = (homotopyCofiber (α ≫ β)).homology i ∧
    (middleRow α β i).X₂ = (homotopyCofiber β).homology i ∧
    (middleRow α β i).X₃ = (homotopyCofiber α).homology (i - 1) := ⟨rfl, rfl, rfl⟩

end HomologicalComplex.CofiberComposition
