/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.HomologyRows

/-!
# Exactness of the composition homology rows

The cofiber sequence of the first map is degreewise split short exact.
Its three homology exactness statements transport through the computed
double-cofiber homology isomorphism and the signed-shift isomorphism.
This proves the three consecutive rows of the composition triangle in
every integer degree. No exactness or comparison-isomorphism outcome
is assumed for any of these rows.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B E : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E)

/-- The connecting exact row identifies with the left composition row. -/
def leftRowIso (i : ℤ) :
    (ShortComplex.mk _ _
      ((cofiberSequence_shortExact (first α β)).δ_comp i (i - 1)
        (by simp [ComplexShape.down_Rel]))) ≅ leftRow α β i :=
  ShortComplex.isoMk (cofiberShiftHomologyIso (homotopyCofiber α) i)
    (Iso.refl _) (projectionHomologyIso α β (i - 1))
    (by
      rw [Iso.refl_hom, Category.comp_id, cofiberSequence_δ]
      rfl)
    (by
      rw [Iso.refl_hom, Category.id_comp, projectionHomologyIso_hom,
        ← homologyMap_comp, inr_projection]
      rfl)

/-- Exactness at the middle cofiber follows from the actual connecting row. -/
theorem leftRow_exact (i : ℤ) : (leftRow α β i).Exact :=
  ShortComplex.exact_of_iso (leftRowIso α β i)
    ((cofiberSequence_shortExact (first α β)).homology_exact₁ i (i - 1)
      (by simp [ComplexShape.down_Rel]))

/-- The homology row of the degreewise split cofiber sequence identifies with the middle row. -/
def middleRowIso (i : ℤ) :
    (ShortComplex.mk
      (homologyMap (cofiberInr (first α β)) i)
      (homologyMap (cofiberProjection (first α β)) i)
      (by
        rw [← homologyMap_comp, (cofiberSequence (first α β)).zero,
          homologyMap_zero])) ≅ middleRow α β i :=
  ShortComplex.isoMk (Iso.refl _) (projectionHomologyIso α β i)
    (cofiberShiftHomologyIso (homotopyCofiber α) i)
    (by
      rw [Iso.refl_hom, Category.id_comp, projectionHomologyIso_hom,
        ← homologyMap_comp, inr_projection]
      rfl)
    (by
      exact projectionHomologyIso_boundary α β i)

/-- Exactness at the cofiber of β is the transported middle homology exactness. -/
theorem middleRow_exact (i : ℤ) : (middleRow α β i).Exact :=
  ShortComplex.exact_of_iso (middleRowIso α β i)
    ((cofiberSequence_shortExact (first α β)).homology_exact₂ i)

/-- The final connecting exact row identifies with the right composition row. -/
def rightRowIso (i : ℤ) :
    (ShortComplex.mk _ _
      ((cofiberSequence_shortExact (first α β)).comp_δ i (i - 1)
        (by simp [ComplexShape.down_Rel]))) ≅ rightRow α β i :=
  ShortComplex.isoMk (projectionHomologyIso α β i)
    (cofiberShiftHomologyIso (homotopyCofiber α) i) (Iso.refl _)
    (by exact projectionHomologyIso_boundary α β i)
    (by
      rw [Iso.refl_hom, Category.comp_id, cofiberSequence_δ]
      rfl)

/-- Exactness at the predecessor cofiber of α is the transported final connecting row. -/
theorem rightRow_exact (i : ℤ) : (rightRow α β i).Exact :=
  ShortComplex.exact_of_iso (rightRowIso α β i)
    ((cofiberSequence_shortExact (first α β)).homology_exact₃ i (i - 1)
      (by simp [ComplexShape.down_Rel]))

/-- The three consecutive local composition rows are all exact. -/
theorem local_exact_rows (i : ℤ) :
    (leftRow α β i).Exact ∧ (middleRow α β i).Exact ∧ (rightRow α β i).Exact :=
  ⟨leftRow_exact α β i, middleRow_exact α β i, rightRow_exact α β i⟩

/-- A vanishing connecting obstruction makes the second local homology map epic. -/
theorem second_epi_of_boundary_zero (i : ℤ) (h : boundary α β i = 0) :
    Epi (homologyMap (second α β) i) :=
  ((middleRow α β i).exact_iff_epi h).1 (middleRow_exact α β i)

/-- A vanishing first local map makes the composition boundary epic. -/
theorem boundary_epi_of_first_zero (i : ℤ)
    (h : homologyMap (first α β) (i - 1) = 0) : Epi (boundary α β i) :=
  ((rightRow α β i).exact_iff_epi h).1 (rightRow_exact α β i)

end HomologicalComplex.CofiberComposition
