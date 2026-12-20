/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Biproduct
public import MathlibExt.Algebra.Homology.SplitNeighbourRows.BiproductModel
public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Realization of the original split-neighbour complex

The original and canonical terms are bilimits of the same three-object diagram.
Native uniqueness gives their actual degree isomorphism. Its projection and inclusion
laws identify the original differential and retain the chosen model maps strictly.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  (R : NeighbourSplitRows K)
  [∀ i, HasBinaryBiproduct (R.B i) (R.H i)]
  [∀ i, HasBinaryBiproduct (R.B i ⊞ R.H i) (R.D i)]

/-- Native uniqueness of the actual term bilimits gives the original degree chart. -/
def realizationDegreeIso (i : ι) : K.X i ≅ R.biproductData.term i :=
  (R.termBiconeIsBilimit i).isLimit.conePointUniqueUpToIso
    ((R.biproductData.rows).termBiconeIsBilimit i).isLimit

/-- The degree chart retains every original projection of the actual term bicone. -/
@[reassoc]
lemma realizationDegreeIso_projection (i : ι) (j : Fin 3) :
    (R.realizationDegreeIso i).hom ≫ (R.biproductData.rows.termBicone i).π j =
      (R.termBicone i).π j :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (R.termBiconeIsBilimit i).isLimit
    (R.biproductData.rows.termBiconeIsBilimit i).isLimit ⟨j⟩

/-- The degree chart retains every original inclusion of the actual term bicone. -/
@[reassoc]
lemma realizationDegreeIso_inclusion (i : ι) (j : Fin 3) :
    (R.termBicone i).ι j ≫ (R.realizationDegreeIso i).hom =
      (R.biproductData.rows.termBicone i).ι j := by
  apply (R.biproductData.rows.termBiconeIsBilimit i).isLimit.hom_ext
  intro k
  rcases k with ⟨k⟩
  change ((R.termBicone i).ι j ≫ (R.realizationDegreeIso i).hom) ≫
      (R.biproductData.rows.termBicone i).π k =
    (R.biproductData.rows.termBicone i).ι j ≫
      (R.biproductData.rows.termBicone i).π k
  simp only [Category.assoc, R.realizationDegreeIso_projection i k,
    (R.termBicone i).ι_π, (R.biproductData.rows.termBicone i).ι_π]

/-- The actual degree charts identify the original complex with its canonical biproduct model. -/
def realizationIso : K ≅ R.biproductData.complex :=
  Hom.isoOfComponents R.realizationDegreeIso (by
    intro i j h
    rw [(R.biproductData.rows).differential_termBicone i j h,
      R.differential_termBicone i j h]
    simp only [Category.assoc, R.realizationDegreeIso_projection_assoc,
      R.realizationDegreeIso_inclusion])

/-- Realization retains the original structural model projection as a strict chain-map square. -/
lemma realizationIso_projection :
    R.realizationIso.hom ≫ R.biproductData.rows.projection = R.projection := by
  apply HomologicalComplex.hom_ext
  intro i
  change (R.realizationDegreeIso i).hom ≫ R.biproductData.rows.projection.f i =
    R.projection.f i
  simpa only [termBicone_homology_projection] using R.realizationDegreeIso_projection i 1

/-- Realization retains the original structural section as a strict chain-map square. -/
lemma realizationIso_section :
    R.section ≫ R.realizationIso.hom = R.biproductData.rows.section := by
  apply HomologicalComplex.hom_ext
  intro i
  change R.section.f i ≫ (R.realizationDegreeIso i).hom = R.biproductData.rows.section.f i
  simpa only [termBicone_homology_inclusion] using R.realizationDegreeIso_inclusion i 1

end HomologicalComplex.NeighbourSplitRows
