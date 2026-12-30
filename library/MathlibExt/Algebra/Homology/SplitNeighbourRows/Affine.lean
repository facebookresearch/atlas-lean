/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Coefficients
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingAffineCoordinates

/-!
# Affine changes of boundary splittings

The native short-complex splitting modification changes the boundary section and
retraction. Original objects, maps, edge identifications and endpoint support remain
fixed. The model projection is unchanged, while the section has an explicit extra term.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w uD vD

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  (R : NeighbourSplitRows K)

/-- Modify only the first native splitting by its existing affine coordinate API. -/
def changeBoundary (a : ∀ i, R.H i ⟶ R.B i) : NeighbourSplitRows K :=
  { R with boundarySplitting := fun i => (R.boundarySplitting i).modify (a i) }

/-- The modified projection is exactly the original chain projection. -/
lemma changeBoundary_projection (a : ∀ i, R.H i ⟶ R.B i) :
    (R.changeBoundary a).projection = R.projection := rfl

/-- The section changes by the original boundary and cycle inclusions. -/
lemma changeBoundary_section_f (a : ∀ i, R.H i ⟶ R.B i) (i : ι) :
    (R.changeBoundary a).section.f i =
      CategoryStruct.comp (X := R.H i) (R.section.f i) (𝟙 (K.X i)) +
        a i ≫ R.b i ≫ R.z i := by
  change ((R.boundarySplitting i).s + a i ≫ R.b i) ≫ R.z i =
    ((R.boundarySplitting i).s ≫ R.z i) ≫ 𝟙 (K.X i) + a i ≫ R.b i ≫ R.z i
  simp only [Preadditive.add_comp, Category.assoc, Category.comp_id]

/-- The boundary retraction changes by the native signed affine formula. -/
lemma changeBoundary_retraction (a : ∀ i, R.H i ⟶ R.B i) (i : ι) :
    ((R.changeBoundary a).boundarySplitting i).r =
      (R.boundarySplitting i).r - R.p i ≫ a i :=
  ShortComplex.Splitting.modify_retraction _ _

/-- The changed section is homotopic to the original section through the original complex. -/
def changeBoundary_sectionHomotopy (a : ∀ i, R.H i ⟶ R.B i) :
    Homotopy R.section ((R.changeBoundary a).section) := by
  let model := (zeroDifferentialFunctor c).obj R.H
  let comparison : model ⟶ model := (R.comparison (R.changeBoundary a)).hom
  let changedSection : model ⟶ K := (R.changeBoundary a).section
  have hc : comparison = 𝟙 model :=
    (R.comparison_hom (R.changeBoundary a)).trans R.section_projection
  have hh : Homotopy R.section (comparison ≫ changedSection) :=
    R.comparisonSectionHomotopy (R.changeBoundary a)
  rw [hc, Category.id_comp] at hh
  exact hh

/-- A nonzero affine section increment gives genuinely distinct sections. -/
lemma changeBoundary_section_ne (a : ∀ i, R.H i ⟶ R.B i) (i : ι)
    (h : a i ≫ R.b i ≫ R.z i ≠ 0) :
    (R.changeBoundary a).section ≠ R.section := by
  intro hs
  let s : R.H i ⟶ K.X i := R.section.f i
  let s' : R.H i ⟶ K.X i := (R.changeBoundary a).section.f i
  have hx : s' = s :=
    congrArg (fun f : (zeroDifferentialFunctor c).obj R.H ⟶ K => f.f i) hs
  have hs' : s' = s ≫ 𝟙 (K.X i) + a i ≫ R.b i ≫ R.z i :=
    R.changeBoundary_section_f a i
  have hsum : s + a i ≫ R.b i ≫ R.z i = s := by
    simpa only [Category.comp_id] using hs'.symm.trans hx
  exact h (add_left_cancel (hsum.trans (add_zero s).symm))

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [F.Additive]

/-- The affine section increment remains its actual coefficient image. -/
lemma map_changeBoundary_section_increment (a : ∀ i, R.H i ⟶ R.B i) (i : ι) :
    F.map ((R.changeBoundary a).section.f i) =
      F.map (X := R.H i) (R.section.f i) + F.map (a i) ≫ F.map (R.b i) ≫ F.map (R.z i) := by
  let s : R.H i ⟶ K.X i := R.section.f i
  let s' : R.H i ⟶ K.X i := (R.changeBoundary a).section.f i
  have hs : s' = s ≫ 𝟙 (K.X i) + a i ≫ R.b i ≫ R.z i :=
    R.changeBoundary_section_f a i
  change F.map s' = F.map s + F.map (a i) ≫ F.map (R.b i) ≫ F.map (R.z i)
  rw [hs, Category.comp_id, F.map_add]
  simp only [F.map_comp]

/-- If coefficients kill the increment, the changed and original section components agree. -/
lemma map_changeBoundary_section_eq (a : ∀ i, R.H i ⟶ R.B i) (i : ι)
    (h : F.map (a i) ≫ F.map (R.b i) ≫ F.map (R.z i) = 0) :
    F.map ((R.changeBoundary a).section.f i) = F.map (R.section.f i) := by
  let s : R.H i ⟶ K.X i := R.section.f i
  let s' : R.H i ⟶ K.X i := (R.changeBoundary a).section.f i
  have hs : F.map s' = F.map s + F.map (a i) ≫ F.map (R.b i) ≫ F.map (R.z i) :=
    R.map_changeBoundary_section_increment F a i
  change F.map s' = F.map s
  rw [hs, h, add_zero]

end HomologicalComplex.NeighbourSplitRows
