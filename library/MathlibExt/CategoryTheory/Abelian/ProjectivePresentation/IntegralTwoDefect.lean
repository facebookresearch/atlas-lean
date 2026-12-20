/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.KernelDefect
public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.CoefficientComposition
public import MathlibExt.Algebra.Homology.ShortComplex.IntegralTensorRightExactControls
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# A nonzero tensor defect of the actual integral two-residue presentation

The native integral rank-one object presents `ZMod2` by reduction. Its
kernel is identified with the original multiplication-by-two inclusion
through an actual short exact sequence. Tensoring with `ZMod2` annihilates
that inclusion and makes the mapped presentation epimorphism invertible.
The actual coefficient defect is therefore the nonzero residue module,
detected by its unit class. No kernel-preservation or defect outcome is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.ShortComplex.IntegralTensorComparison

namespace CategoryTheory.ProjectivePresentation.IntegralTwo

local notation "C" => ModuleCat.{0} ℤ

/-- Actual reduction modulo two is an integral-linear map. -/
def residueLinear : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- The original reduction morphism presents the native two-residue object. -/
def residueReduction : rankOne ⟶ residueTwo := ModuleCat.ofHom residueLinear

/-- Native surjectivity of integer casting makes the actual reduction epic. -/
instance residueReduction_epi : Epi residueReduction := by
  apply (ModuleCat.epi_iff_surjective _).2
  change Function.Surjective ((↑) : ℤ → ZMod 2)
  exact ZMod.intCast_surjective

/-- The native integral free rank-one object is projective. -/
instance rankOne_projective : Projective rankOne := by
  infer_instance

/-- The actual native presentation uses the original rank-one object and reduction. -/
def integerTwoPresentation : ProjectivePresentation residueTwo where
  p := rankOne
  f := residueReduction

/-- Multiplication by two followed by reduction is the actual zero composite. -/
lemma scalarTwo_reduction_zero : (ShortComplex.IntegralTensorComparison.scalarShortComplex 2).g ≫
    residueReduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((2 * x : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul]
  norm_num

/-- The actual integral relation row has multiplication by two and reduction as its maps. -/
def integerTwoRow : ShortComplex C :=
  ShortComplex.mk (ShortComplex.IntegralTensorComparison.scalarShortComplex 2).g
    residueReduction scalarTwo_reduction_zero

/-- The native scalar-two monomorphism is the actual relation inclusion of this row. -/
instance integerTwoRow_mono_f : Mono integerTwoRow.f := scalarTwo_mono

/-- The actual integer kernel of reduction is the range of multiplication by two. -/
lemma integerTwoRow_exact : integerTwoRow.Exact := by
  apply (ShortComplex.moduleCat_exact_iff integerTwoRow).2
  intro z hz
  change (z : ZMod 2) = 0 at hz
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).1 hz
  refine ⟨n, ?_⟩
  change (2 : ℤ) * n = z
  exact hn.symm

/-- The original integer relation row is short exact, with no supplied exactness outcome. -/
lemma integerTwoRow_shortExact : integerTwoRow.ShortExact where
  exact := integerTwoRow_exact
  mono_f := inferInstance
  epi_g := inferInstance

/-- The actual relation kernel chart is the unique native kernel comparison of the relation row. -/
def integerTwoRelationsIso : rankOne ≅ kernel integerTwoPresentation.f :=
  integerTwoRow_exact.fIsKernel.conePointUniqueUpToIso (kernelIsKernel integerTwoPresentation.f)

/-- The relation chart followed by the native presentation kernel inclusion is scalar two. -/
@[reassoc (attr := simp)]
lemma integerTwoRelationsIso_inclusion :
    integerTwoRelationsIso.hom ≫ kernel.ι integerTwoPresentation.f =
      (ShortComplex.IntegralTensorComparison.scalarShortComplex 2).g :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- Tensoring annihilates the actual original presentation kernel inclusion. -/
lemma tensor_mapped_relation_zero : tensorTwo.map (kernel.ι integerTwoPresentation.f) = 0 := by
  apply (cancel_epi (tensorTwo.map integerTwoRelationsIso.hom)).mp
  rw [← Functor.map_comp, integerTwoRelationsIso_inclusion, comp_zero]
  exact mapped_scalar_two_last_zero

/-- Exactness of the actual mapped row makes the mapped presentation epimorphism monic. -/
lemma tensor_mapped_presentation_mono : Mono (tensorTwo.map integerTwoPresentation.f) := by
  exact (ShortComplex.exact_iff_mono
    (S := (ShortComplex.kernelSequence integerTwoPresentation.f).map tensorTwo)
    tensor_mapped_relation_zero).1 (mapped_kernelSequence_exact integerTwoPresentation tensorTwo)

/-- The actual mapped presentation epimorphism is invertible after tensoring. -/
lemma tensor_mapped_presentation_isIso : IsIso (tensorTwo.map integerTwoPresentation.f) := by
  letI := tensor_mapped_presentation_mono
  letI := mapped_presentation_epi integerTwoPresentation tensorTwo
  exact isIso_of_mono_of_epi _

/-- The original tensor defect is identified with the residue through native zero-kernel charts. -/
def integerTwoDefectIso :
    kernel (tensorTwo.map (kernel.ι integerTwoPresentation.f)) ≅ residueTwo :=
  kernelIsoOfEq tensor_mapped_relation_zero ≪≫ kernelZeroIsoSource ≪≫
    tensorTwo.mapIso integerTwoRelationsIso.symm ≪≫ ρ_ residueTwo

/-- The actual unit residue is a class in the original presentation coefficient defect. -/
def integerTwoDefectClass (x : ZMod 2) :
    kernel (tensorTwo.map (kernel.ι integerTwoPresentation.f)) := integerTwoDefectIso.inv x

/-- The constructed native defect chart reads the original residue of each actual class. -/
@[simp]
lemma integerTwoDefectClass_read (x : ZMod 2) :
    integerTwoDefectIso.hom (integerTwoDefectClass x) = x := by
  have h := congrArg (fun f : residueTwo ⟶ residueTwo => f x) integerTwoDefectIso.inv_hom_id
  simpa only [integerTwoDefectClass, ModuleCat.comp_apply, ModuleCat.id_apply] using h

/-- The unit residue gives a genuinely nonzero presentation coefficient defect class. -/
lemma integerTwoDefectClass_one_ne_zero : integerTwoDefectClass 1 ≠ 0 := by
  intro h
  have h' := congrArg (fun x => integerTwoDefectIso.hom x) h
  simpa only [integerTwoDefectClass_read, map_zero, one_ne_zero] using h'

/-- The actual native presentation defect is nonzero. -/
lemma integerTwoDefect_not_isZero :
    ¬ IsZero (kernel (tensorTwo.map (kernel.ι integerTwoPresentation.f))) := by
  intro h
  have h' := congrArg (fun f :
      kernel (tensorTwo.map (kernel.ι integerTwoPresentation.f)) ⟶
        kernel (tensorTwo.map (kernel.ι integerTwoPresentation.f)) =>
      f (integerTwoDefectClass 1)) (h.eq_of_src (𝟙 _) 0)
  exact integerTwoDefectClass_one_ne_zero
    (by simpa only [ModuleCat.id_apply, ModuleCat.zero_apply] using h')

/-- The actual nonzero defect obstructs invertibility of the native
presentation kernel comparison. -/
lemma integerTwo_kernelComparison_not_isIso :
    ¬ IsIso (kernelComparison integerTwoPresentation.f tensorTwo) := by
  intro h
  exact integerTwoDefect_not_isZero
    ((leftDefect_isZero_iff_kernelComparison_isIso integerTwoPresentation tensorTwo).2 h)

/-- The same actual nonflat coefficient does not preserve the original short exact kernel row. -/
lemma tensor_mapped_integerTwo_kernelRow_not_shortExact :
    ¬ ((ShortComplex.kernelSequence integerTwoPresentation.f).map tensorTwo).ShortExact := by
  intro h
  exact integerTwoDefect_not_isZero
    ((leftDefect_isZero_iff_mapped_kernelSequence_shortExact integerTwoPresentation tensorTwo).2 h)

/-- The actual coefficient comparison row still remains short exact and records the defect. -/
lemma integerTwo_coefficientDefectRow_shortExact :
    (coefficientDefectRow integerTwoPresentation tensorTwo).ShortExact :=
  coefficientDefectRow_shortExact integerTwoPresentation tensorTwo

end CategoryTheory.ProjectivePresentation.IntegralTwo
