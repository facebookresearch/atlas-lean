/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.DoubleSection
public import Mathlib.Tactic

/-!
# The double-cofiber deformation

The double cofiber has four degreewise coordinates: two copies of the
shifted A term, the intermediate B term and the final E term. Projection
followed by section retains B and E and mixes the second A coordinate
into B through α. The difference from the identity is contracted by the
negative map from the second A coordinate to the first A coordinate in
the adjacent degree. Its two differential terms cancel the A differential.
This gives a deformation without a supplied homotopy-equivalence premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E)

/-- The contraction projects the second shifted A term into the first shifted A term. -/
def retractionHomComponent (i j : ℤ) :
    (homotopyCofiber (first α β)).X i ⟶ (homotopyCofiber (first α β)).X j :=
  if hji : (ComplexShape.down ℤ).Rel j i then
    -(homotopyCofiber.sndX (first α β) i ≫
      homotopyCofiber.fstX (α ≫ β) i (i - 1) (by simp [ComplexShape.down_Rel]) ≫
      homotopyCofiber.inlX α (i - 1) i (by simp [ComplexShape.down_Rel]) ≫
      homotopyCofiber.inlX (first α β) i j hji)
  else 0

/-- The contraction is supported on adjacent degrees. -/
theorem retractionHomComponent_zero (i j : ℤ)
    (hji : ¬ (ComplexShape.down ℤ).Rel j i) :
    retractionHomComponent α β i j = 0 :=
  dite_eq_right hji

/-- The contraction vanishes on the complete outer left coordinate. -/
@[reassoc] theorem inlX_retractionHomComponent (i j k : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX (first α β) i j hji ≫
      retractionHomComponent α β j k = 0 := by
  by_cases hkj : (ComplexShape.down ℤ).Rel k j
  · simp only [retractionHomComponent, dite_eq_left hkj,
      Preadditive.comp_neg, Category.assoc,
      homotopyCofiber.inlX_sndX_assoc, Limits.zero_comp, neg_zero]
  · rw [retractionHomComponent_zero _ _ _ _ hkj, Limits.comp_zero]

/-- The final E coordinate is killed by the contraction. -/
@[reassoc] theorem inrX_inrX_retractionHomComponent (i j : ℤ) :
    homotopyCofiber.inrX (α ≫ β) i ≫ homotopyCofiber.inrX (first α β) i ≫
      retractionHomComponent α β i j = 0 := by
  by_cases hji : (ComplexShape.down ℤ).Rel j i
  · simp only [retractionHomComponent, dite_eq_left hji,
      Preadditive.comp_neg, Category.assoc,
      homotopyCofiber.inrX_sndX_assoc, Category.id_comp,
      homotopyCofiber.inrX_fstX_assoc, Limits.zero_comp, neg_zero]
  · rw [retractionHomComponent_zero _ _ _ _ hji, Limits.comp_zero, Limits.comp_zero]

/-- The second A coordinate contracts with the required negative sign. -/
@[reassoc] theorem inlX_inrX_retractionHomComponent (i j k : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i)
    (hkj : (ComplexShape.down ℤ).Rel k j) :
    homotopyCofiber.inlX (α ≫ β) i j hji ≫
      homotopyCofiber.inrX (first α β) j ≫ retractionHomComponent α β j k =
        -(homotopyCofiber.inlX α i j hji ≫
          homotopyCofiber.inlX (first α β) j k hkj) := by
  have hi : i = j - 1 := by
    simp only [ComplexShape.down_Rel] at hji
    omega
  subst i
  simp only [retractionHomComponent, dite_eq_left hkj,
    Preadditive.comp_neg, Category.assoc,
    homotopyCofiber.inrX_sndX_assoc, Category.id_comp,
    homotopyCofiber.inlX_fstX_assoc]

/-- The two differential terms of the contraction give the deformation difference. -/
theorem retractionHomComponent_differential (i : ℤ) :
    (projection α β ≫ sectionMap α β).f i =
      (homotopyCofiber (first α β)).d i (i - 1) ≫
        retractionHomComponent α β (i - 1) i +
      retractionHomComponent α β i (i + 1) ≫
        (homotopyCofiber (first α β)).d (i + 1) i +
      (𝟙 (homotopyCofiber (first α β))).f i := by
  have hp : (ComplexShape.down ℤ).Rel i (i - 1) := by
    simp [ComplexShape.down_Rel]
  have hpp : (ComplexShape.down ℤ).Rel (i - 1) (i - 2) := by
    simp [ComplexShape.down_Rel]
  have hn : (ComplexShape.down ℤ).Rel (i + 1) i := by
    simp [ComplexShape.down_Rel]
  apply homotopyCofiber.ext_from_X (first α β) (i - 1) i hp
  · apply homotopyCofiber.ext_from_X α (i - 2) (i - 1) hpp
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
        Preadditive.comp_add, Preadditive.add_comp, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.assoc,
        inlX_inlX_projection_assoc, Limits.zero_comp,
        homotopyCofiber.inlX_d_assoc (first α β) i (i - 1) (i - 2) hp hpp,
        inlX_retractionHomComponent, inlX_retractionHomComponent_assoc,
        inlX_first_assoc, inlX_inrX_retractionHomComponent,
        Limits.comp_zero, neg_zero, zero_add, add_zero, Category.comp_id]
      abel
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
        Preadditive.comp_add, Preadditive.add_comp, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.assoc,
        inrX_inlX_projection_assoc, inlX_sectionMap,
        homotopyCofiber.inlX_d_assoc (first α β) i (i - 1) (i - 2) hp hpp,
        inlX_retractionHomComponent, inlX_retractionHomComponent_assoc,
        inrX_first_assoc, inrX_inrX_retractionHomComponent,
        Limits.comp_zero, neg_zero, zero_add, add_zero, Category.comp_id]
  · apply homotopyCofiber.ext_from_X (α ≫ β) (i - 1) i hp
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
        Preadditive.comp_add, Preadditive.add_comp, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.assoc,
        inlX_inrX_projection_assoc, inlX_sectionMap,
        homotopyCofiber.inrX_d_assoc,
        homotopyCofiber.inlX_d_assoc (α ≫ β) i (i - 1) (i - 2) hp hpp,
        inlX_inrX_retractionHomComponent, inlX_inrX_retractionHomComponent_assoc,
        inrX_inrX_retractionHomComponent,
        homotopyCofiber.inlX_d_assoc (first α β) (i + 1) i (i - 1) hn hp,
        homotopyCofiber.inlX_d_assoc α i (i - 1) (i - 2) hp hpp,
        inlX_first_assoc, Limits.comp_zero, neg_zero, zero_add, add_zero,
        Category.comp_id]
      abel
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
        Preadditive.comp_add, Preadditive.add_comp, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.assoc,
        inrX_inrX_projection_assoc, inrX_sectionMap,
        homotopyCofiber.inrX_d_assoc, inrX_inrX_retractionHomComponent,
        inrX_inrX_retractionHomComponent_assoc,
        Limits.comp_zero, neg_zero, zero_add, add_zero, Category.comp_id]

/-- Projection followed by section is constructively homotopic to the identity. -/
def projectionSectionHomotopy : Homotopy (projection α β ≫ sectionMap α β) (𝟙 _) where
  hom := retractionHomComponent α β
  zero := retractionHomComponent_zero α β
  comm i := by
    have hp : (ComplexShape.down ℤ).Rel i (i - 1) := by
      simp [ComplexShape.down_Rel]
    have hn : (ComplexShape.down ℤ).Rel (i + 1) i := by
      simp [ComplexShape.down_Rel]
    rw [dNext_eq _ hp, prevD_eq _ hn]
    exact retractionHomComponent_differential α β i

/-- The deformation keeps its explicit negative A-coordinate component. -/
theorem projectionSectionHomotopy_hom (i j : ℤ) :
    (projectionSectionHomotopy α β).hom i j = retractionHomComponent α β i j := rfl

end HomologicalComplex.CofiberComposition
