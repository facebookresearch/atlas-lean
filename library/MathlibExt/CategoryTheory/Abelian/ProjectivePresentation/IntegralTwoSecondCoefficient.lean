/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.IntegralTwoDefect
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# A second actual tensor coefficient kills the integral presentation defect

The first tensor coefficient gives a nonzero two-residue presentation
defect. Tensoring it by `ZMod3` gives zero: pure tensors are annihilated by
two on the second factor and by three on the first factor, and `3-2=1`.
The composite presentation defect is also zero. Its native comparison is
invertible for the actual zero mapped inclusion, without a flatness or
desired-comparison premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.ShortComplex.IntegralTensorComparison

namespace CategoryTheory.ProjectivePresentation.IntegralTwo

local notation "C" => ModuleCat.{0} ℤ

/-- The actual three-residue tensor coefficient is the native tensor-left functor. -/
abbrev tensorThree : C ⥤ C := MonoidalCategory.tensorLeft (ModuleCat.of ℤ (ZMod 3))

/-- The native closed structure makes the second coefficient additive. -/
instance tensorThree_additive : tensorThree.Additive := by infer_instance

/-- The second coefficient is right exact by its native left-adjoint structure. -/
instance tensorThree_preservesFiniteColimits : PreservesFiniteColimits tensorThree := by
  infer_instance

/-- Three annihilates every actual residue in the second coefficient's tensor factor. -/
lemma three_smul_residueThree (x : ZMod 3) : (3 : ℤ) • x = 0 := by
  norm_num [zsmul_eq_mul]

/-- The actual tensor of the three- and two-residue modules is zero by scalar annihilation. -/
lemma tensorThree_residueTwo_isZero : IsZero (tensorThree.obj residueTwo) := by
  apply IsZero.iff_id_eq_zero.2
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x = 0
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul m n =>
    have h₂ : (2 : ℤ) • (m ⊗ₜ[ℤ] n) = 0 := by
      rw [← TensorProduct.tmul_smul, two_smul_residue, TensorProduct.tmul_zero]
    have h₃ : (3 : ℤ) • (m ⊗ₜ[ℤ] n) = 0 := by
      rw [TensorProduct.smul_tmul', three_smul_residueThree, TensorProduct.zero_tmul]
    have h : (3 : ℤ) • (m ⊗ₜ[ℤ] n) - (2 : ℤ) • (m ⊗ₜ[ℤ] n) = m ⊗ₜ[ℤ] n := by
      rw [← sub_smul]
      norm_num
    rw [← h, h₃, h₂, sub_self]
  | add x y hx hy => simp only [hx, hy, add_zero]

/-- The second coefficient kills the actual nonzero first presentation defect object. -/
lemma tensorThree_firstDefect_isZero :
    IsZero (tensorThree.obj (kernel (tensorTwo.map (kernel.ι integerTwoPresentation.f)))) :=
  tensorThree_residueTwo_isZero.of_iso (tensorThree.mapIso integerTwoDefectIso)

/-- The second coefficient also kills the actual first image of the original relation object. -/
lemma tensorThree_mappedRelations_isZero :
    IsZero (tensorThree.obj (tensorTwo.obj (kernel integerTwoPresentation.f))) :=
  tensorThree_residueTwo_isZero.of_iso
    (tensorThree.mapIso (tensorTwo.mapIso integerTwoRelationsIso.symm ≪≫ ρ_ residueTwo))

/-- The native kernel of the actual composite mapped inclusion is consequently zero. -/
lemma composite_coefficientDefect_isZero :
    IsZero (kernel ((tensorTwo ⋙ tensorThree).map (kernel.ι integerTwoPresentation.f))) := by
  apply IsZero.iff_id_eq_zero.2
  apply (cancel_mono (kernel.ι
    ((tensorTwo ⋙ tensorThree).map (kernel.ι integerTwoPresentation.f)))).mp
  rw [Category.id_comp, zero_comp]
  exact tensorThree_mappedRelations_isZero.eq_of_tgt _ _

/-- The actual second-stage native comparison is invertible for the zero mapped inclusion. -/
lemma second_coefficient_kernelComparison_isIso :
    IsIso (kernelComparison (tensorTwo.map (kernel.ι integerTwoPresentation.f)) tensorThree) := by
  letI := preservesKernel_zero' tensorThree
    (tensorTwo.map (kernel.ι integerTwoPresentation.f)) tensor_mapped_relation_zero
  rw [← PreservesKernel.iso_hom]
  infer_instance

/-- The first actual nonzero unit class maps to zero under the second coefficient. -/
lemma second_coefficient_kills_first_unit :
    tensorThree.map (ModuleCat.ofHom
      (LinearMap.toSpanSingleton ℤ
        (kernel (tensorTwo.map (kernel.ι integerTwoPresentation.f)))
        (integerTwoDefectClass 1))) = 0 :=
  tensorThree_firstDefect_isZero.eq_of_tgt _ _

/-- The actual composite coefficient kernel comparison is invertible because its defect vanishes. -/
lemma composite_presentation_kernelComparison_isIso :
    IsIso (kernelComparison integerTwoPresentation.f (tensorTwo ⋙ tensorThree)) :=
  (leftDefect_isZero_iff_kernelComparison_isIso integerTwoPresentation
    (tensorTwo ⋙ tensorThree)).1 composite_coefficientDefect_isZero

/-- The same actual composite coefficient preserves the original presentation kernel row. -/
lemma composite_mapped_kernelSequence_shortExact :
    ((ShortComplex.kernelSequence integerTwoPresentation.f).map
      (tensorTwo ⋙ tensorThree)).ShortExact :=
  (leftDefect_isZero_iff_mapped_kernelSequence_shortExact integerTwoPresentation
    (tensorTwo ⋙ tensorThree)).1 composite_coefficientDefect_isZero

end CategoryTheory.ProjectivePresentation.IntegralTwo
