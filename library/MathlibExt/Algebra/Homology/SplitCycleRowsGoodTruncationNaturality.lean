/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitCycleRowsGoodTruncation

/-!
# Actual cycle and homology squares of the truncated split row

The structural inclusions and their quotient squares are computed from
the constructed cut families. Applying the existing split-row homology
naturality theorem then gives the comparison for every additive functor.
The original row need not be strictly supported above the cut.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex₂

namespace HomologicalComplex.SplitCycleRows

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {K : ChainComplex Cᵒᵖ ℤ} {e : ℤ ≃ ℤ} (R : SplitCycleRows K e) (n : ℤ)

/-- The actual structural cycles inclusion of the good-truncated row. -/
abbrev goodTruncCycleInclusion (i : ℤ) : (R.goodTruncGE n).Z i ⟶ R.Z i :=
  retainedFamilyι R.Z n i

/-- The actual structural homology inclusion of the good-truncated row. -/
abbrev goodTruncHomologyInclusion (i : ℤ) : (R.goodTruncGE n).H i ⟶ R.H i :=
  retainedFamilyι R.H n i

/-- The actual structural boundaries inclusion of the good-truncated row. -/
abbrev goodTruncBoundaryInclusion (i : ℤ) : (R.goodTruncGE n).B i ⟶ R.B i :=
  retainedFamilyι R.B n i

/-- The constructed cycles inclusion has the actual truncated-to-original term square. -/
@[reassoc]
lemma goodTruncCycleInclusion_z (i : ℤ) :
    R.goodTruncCycleInclusion n i ≫ R.z i =
      (R.goodTruncGE n).z i ≫ (rowGoodTruncGEι K n).f i :=
  (R.goodTrunc_z_ι n i).symm

/-- The constructed homology inclusion has the original supplied quotient square. -/
@[reassoc]
lemma goodTrunc_p_homologyInclusion (i : ℤ) :
    (R.goodTruncGE n).p i ≫ R.goodTruncHomologyInclusion n i =
      R.goodTruncCycleInclusion n i ≫ R.p i :=
  retainedFamilyMap_ι R.p n i

/-- The constructed boundaries inclusion has the original supplied boundary square. -/
@[reassoc]
lemma goodTrunc_b_cycleInclusion (i : ℤ) :
    (R.goodTruncGE n).b i ≫ R.goodTruncCycleInclusion n i =
      R.goodTruncBoundaryInclusion n i ≫ R.b i :=
  retainedFamilyMap_ι R.b n i

/-- The structural cycles square induces the actual native cycles square. -/
@[reassoc]
lemma goodTrunc_nativeCyclesIso_naturality (i : ℤ) :
    ((R.goodTruncGE n).nativeCyclesIso i).hom ≫
        cyclesMap (rowGoodTruncGEι K n) i =
      R.goodTruncCycleInclusion n i ≫ (R.nativeCyclesIso i).hom :=
  (R.goodTruncGE n).nativeCyclesIso_naturality R (rowGoodTruncGEι K n) i
    (R.goodTruncCycleInclusion n i) (R.goodTruncCycleInclusion_z n i)

/-- Retained structural cycles identify with the supplied original cycles. -/
def goodTruncCycleIso (i : ℤ) (hi : n ≤ i) : (R.goodTruncGE n).Z i ≅ R.Z i :=
  retainedFamilyIso R.Z n i hi

/-- Retained structural boundaries identify with the supplied original boundaries. -/
def goodTruncBoundaryIso (i : ℤ) (hi : n ≤ i) : (R.goodTruncGE n).B i ≅ R.B i :=
  retainedFamilyIso R.B n i hi

/-- Retained structural homology identifies with the supplied original homology. -/
def goodTruncHomologyIso (i : ℤ) (hi : n ≤ i) : (R.goodTruncGE n).H i ≅ R.H i :=
  retainedFamilyIso R.H n i hi

/-- The retained structural cycles chart is the constructed cycles inclusion. -/
@[simp]
lemma goodTruncCycleIso_hom (i : ℤ) (hi : n ≤ i) :
    (R.goodTruncCycleIso n i hi).hom = R.goodTruncCycleInclusion n i :=
  (retainedFamilyι_of_le R.Z n i hi).symm

/-- The retained structural homology chart is the constructed homology inclusion. -/
@[simp]
lemma goodTruncHomologyIso_hom (i : ℤ) (hi : n ≤ i) :
    (R.goodTruncHomologyIso n i hi).hom = R.goodTruncHomologyInclusion n i :=
  (retainedFamilyι_of_le R.H n i hi).symm

/-- The actual retained native cycles map is invertible, by the computed structural square. -/
instance goodTrunc_cyclesMap_isIso (i : ℤ) (hi : n ≤ i) :
    IsIso (cyclesMap (rowGoodTruncGEι K n) i) := by
  haveI : IsIso (R.goodTruncCycleInclusion n i) := by
    rw [← R.goodTruncCycleIso_hom n i hi]
    infer_instance
  haveI : IsIso (((R.goodTruncGE n).nativeCyclesIso i).hom ≫
      cyclesMap (rowGoodTruncGEι K n) i) := by
    rw [R.goodTrunc_nativeCyclesIso_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((R.goodTruncGE n).nativeCyclesIso i).hom _

variable (F : C ⥤ D) [F.Additive]

/-- Existing split-row homology naturality applies to the constructed original inclusion. -/
@[reassoc]
lemma goodTrunc_mapHomologyIso_naturality (i : ℤ) :
    homologyMap ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).map
        (rowGoodTruncGEι K n)) i ≫ (R.mapHomologyIso F.op i).hom =
      ((R.goodTruncGE n).mapHomologyIso F.op i).hom ≫
        F.op.map (R.goodTruncHomologyInclusion n i) :=
  (R.goodTruncGE n).mapHomologyIso_hom_naturality F.op R (rowGoodTruncGEι K n) i
    (R.goodTruncCycleInclusion n i) (R.goodTruncHomologyInclusion n i)
    (R.goodTruncCycleInclusion_z n i) (R.goodTrunc_p_homologyInclusion n i)

/-- Additive functors preserve retained homology of this actual split-row inclusion. -/
instance goodTrunc_mapped_homologyMap_isIso (i : ℤ) (hi : n ≤ i) :
    IsIso (homologyMap ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).map
      (rowGoodTruncGEι K n)) i) := by
  haveI : IsIso (R.goodTruncHomologyInclusion n i) := by
    rw [← R.goodTruncHomologyIso_hom n i hi]
    infer_instance
  haveI : IsIso (homologyMap ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).map
      (rowGoodTruncGEι K n)) i ≫ (R.mapHomologyIso F.op i).hom) := by
    rw [R.goodTrunc_mapHomologyIso_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (R.mapHomologyIso F.op i).hom

/-- The actual retained mapped homology map is its own constructed isomorphism. -/
def goodTruncMappedInclusionHomologyIso (i : ℤ) (hi : n ≤ i) :
    ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).obj
        (rowGoodTruncGE K n)).homology i ≅
      ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).obj K).homology i := by
  letI := R.goodTrunc_mapped_homologyMap_isIso n F i hi
  exact asIso (homologyMap ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).map
    (rowGoodTruncGEι K n)) i)

/-- The retained mapped inclusion chart agrees with both original split homology comparisons. -/
lemma goodTruncMappedInclusionHomologyIso_comparison (i : ℤ) (hi : n ≤ i) :
    R.goodTruncMappedInclusionHomologyIso n F i hi ≪≫ R.mapHomologyIso F.op i =
      (R.goodTruncGE n).mapHomologyIso F.op i ≪≫ F.op.mapIso (R.goodTruncHomologyIso n i hi) := by
  apply Iso.ext
  simpa only [Iso.trans_hom, Functor.mapIso_hom, goodTruncMappedInclusionHomologyIso,
    asIso_hom, R.goodTruncHomologyIso_hom] using R.goodTrunc_mapHomologyIso_naturality n F i

end HomologicalComplex.SplitCycleRows
