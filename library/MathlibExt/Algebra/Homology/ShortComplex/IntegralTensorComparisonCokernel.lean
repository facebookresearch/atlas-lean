/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.IntegralTensorRightExactControls

/-!
# The actual cokernel class of the nonflat tensor homology comparison

The image-homology residue chart descends through the native cokernel of
the zero scalar-two comparison. Its section comes from the same original
homology chart. These two actual maps identify the comparison cokernel with
`ZMod 2` and detect its nonzero unit class. Native scalar cokernel maps
retain that residue under odd scalar three and kill it under scalar two.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex.IntegralTensorComparison

/-- The actual residue chart descends through the native scalar-two comparison cokernel. -/
def tensorTwoComparisonCokernelReader :
    cokernel (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) ⟶ residueTwo :=
  cokernel.desc (homologyCokernelComparison (scalarShortComplex 2) tensorTwo)
    tensorTwoHomologyIso.hom (by rw [tensorTwo_comparison_zero, zero_comp])

/-- The native cokernel projection followed by the reader is the original homology chart. -/
@[reassoc (attr := simp)]
lemma tensorTwoComparisonCokernelReader_characteristic :
    cokernel.π (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) ≫
      tensorTwoComparisonCokernelReader = tensorTwoHomologyIso.hom := by
  apply cokernel.π_desc

/-- The original inverse homology chart gives an actual section of the cokernel residue reader. -/
def tensorTwoComparisonCokernelSection :
    residueTwo ⟶ cokernel (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) :=
  tensorTwoHomologyIso.inv ≫
    cokernel.π (homologyCokernelComparison (scalarShortComplex 2) tensorTwo)

/-- The residue section cancels with its reader by the original native homology chart. -/
@[reassoc (attr := simp)]
lemma tensorTwoComparisonCokernelSection_reader :
    tensorTwoComparisonCokernelSection ≫ tensorTwoComparisonCokernelReader = 𝟙 residueTwo := by
  rw [tensorTwoComparisonCokernelSection, Category.assoc,
    tensorTwoComparisonCokernelReader_characteristic, Iso.inv_hom_id]

/-- Epimorphy of the native cokernel projection gives the opposite cancellation. -/
@[reassoc (attr := simp)]
lemma tensorTwoComparisonCokernelReader_section :
    tensorTwoComparisonCokernelReader ≫ tensorTwoComparisonCokernelSection =
      𝟙 (cokernel (homologyCokernelComparison (scalarShortComplex 2) tensorTwo)) := by
  apply (cancel_epi (cokernel.π
    (homologyCokernelComparison (scalarShortComplex 2) tensorTwo))).mp
  rw [← Category.assoc, tensorTwoComparisonCokernelReader_characteristic,
    tensorTwoComparisonCokernelSection, ← Category.assoc, Iso.hom_inv_id_assoc,
    Category.comp_id]

/-- The actual native comparison cokernel is the residue module, by the constructed reader. -/
def tensorTwoComparisonCokernelIso :
    cokernel (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) ≅ residueTwo where
  hom := tensorTwoComparisonCokernelReader
  inv := tensorTwoComparisonCokernelSection
  hom_inv_id := tensorTwoComparisonCokernelReader_section
  inv_hom_id := tensorTwoComparisonCokernelSection_reader

/-- The unit homology cycle gives the actual native cokernel class. -/
def tensorTwoComparisonCokernelUnit :
    cokernel (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) :=
  (cokernel.π (homologyCokernelComparison (scalarShortComplex 2) tensorTwo))
    (tensorTwoHomologyClass 1)

/-- The constructed residue reader detects the actual unit cokernel class. -/
@[simp]
lemma tensorTwoComparisonCokernelUnit_read :
    tensorTwoComparisonCokernelReader tensorTwoComparisonCokernelUnit = (1 : ZMod 2) := by
  have h := congrArg (fun f => f (tensorTwoHomologyClass 1))
    tensorTwoComparisonCokernelReader_characteristic
  simpa only [tensorTwoComparisonCokernelUnit, ModuleCat.comp_apply,
    tensorTwoHomologyClass_read] using h

/-- The native cokernel class is nonzero by its actual unit residue readout. -/
lemma tensorTwoComparisonCokernelUnit_ne_zero : tensorTwoComparisonCokernelUnit ≠ 0 := by
  intro h
  have h' := congrArg (fun x => tensorTwoComparisonCokernelReader x) h
  simpa only [tensorTwoComparisonCokernelUnit_read, map_zero, one_ne_zero] using h'

/-- The comparison cokernel is genuinely nonzero, without an assumed defect outcome. -/
lemma tensorTwoComparisonCokernel_not_isZero :
    ¬ IsZero (cokernel (homologyCokernelComparison (scalarShortComplex 2) tensorTwo)) := by
  intro h
  have h' := congrArg (fun f :
      cokernel (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) ⟶
        cokernel (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) =>
      f tensorTwoComparisonCokernelUnit) (h.eq_of_src (𝟙 _) 0)
  exact tensorTwoComparisonCokernelUnit_ne_zero
    (by simpa only [ModuleCat.id_apply, ModuleCat.zero_apply] using h')

/-- Native cokernel mapping applies the actual scalar endomorphisms to the comparison. -/
def tensorTwoComparisonCokernelScalar (r : ℤ) :
    cokernel (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) ⟶
      cokernel (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) :=
  cokernel.map (homologyCokernelComparison (scalarShortComplex 2) tensorTwo)
    (homologyCokernelComparison (scalarShortComplex 2) tensorTwo)
    (r • 𝟙 (tensorTwo.obj (scalarShortComplex 2).homology))
    (r • 𝟙 ((scalarShortComplex 2).map tensorTwo).homology)
    (by simp only [tensorTwo_comparison_zero, zero_comp, comp_zero])

/-- The actual cokernel scalar map retains its original projection characteristic. -/
@[reassoc]
lemma tensorTwoComparisonCokernelScalar_characteristic (r : ℤ) :
    cokernel.π (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) ≫
      tensorTwoComparisonCokernelScalar r =
        (r • 𝟙 ((scalarShortComplex 2).map tensorTwo).homology) ≫
          cokernel.π (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) := by
  apply cokernel.π_desc

/-- The original homology readout intertwines the actual native cokernel scalar maps. -/
@[reassoc]
lemma tensorTwoComparisonCokernelScalar_reader (r : ℤ) :
    tensorTwoComparisonCokernelScalar r ≫ tensorTwoComparisonCokernelReader =
      tensorTwoComparisonCokernelReader ≫ (r • 𝟙 residueTwo) := by
  apply (cancel_epi (cokernel.π
    (homologyCokernelComparison (scalarShortComplex 2) tensorTwo))).mp
  rw [← Category.assoc, tensorTwoComparisonCokernelScalar_characteristic,
    Category.assoc, tensorTwoComparisonCokernelReader_characteristic,
    ← Category.assoc, tensorTwoComparisonCokernelReader_characteristic]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

/-- Odd scalar three retains the actual unit cokernel residue. -/
lemma tensorTwoComparisonCokernel_three_unit_read :
    tensorTwoComparisonCokernelReader
      (tensorTwoComparisonCokernelScalar 3 tensorTwoComparisonCokernelUnit) = 1 := by
  have h := congrArg (fun f => f tensorTwoComparisonCokernelUnit)
    (tensorTwoComparisonCokernelScalar_reader 3)
  simpa only [ModuleCat.comp_apply, tensorTwoComparisonCokernelUnit_read,
    ModuleCat.id_apply, three_smul_residue] using h

/-- Scalar two kills the same actual unit cokernel residue. -/
lemma tensorTwoComparisonCokernel_two_unit_read :
    tensorTwoComparisonCokernelReader
      (tensorTwoComparisonCokernelScalar 2 tensorTwoComparisonCokernelUnit) = 0 := by
  have h := congrArg (fun f => f tensorTwoComparisonCokernelUnit)
    (tensorTwoComparisonCokernelScalar_reader 2)
  simpa only [ModuleCat.comp_apply, tensorTwoComparisonCokernelUnit_read,
    ModuleCat.id_apply, two_smul_residue] using h

end CategoryTheory.ShortComplex.IntegralTensorComparison
