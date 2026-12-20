/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.TensorKernelComparison
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Two independent integer tensor-kernel failures

Tensoring multiplication by two with $\mathbb Z/2$ makes it zero on a
nonzero tensor source. Its kernel comparison is monic but not epic and
its mapped-row homology is nonzero. Tensoring the original cokernel
projection makes that projection invertible. This second kernel
comparison is epic but not monic and has zero mapped-row homology.
Both failures use the same native tensor functor and original integer map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace TensorKernelIntegerControls

abbrev UnitModule : ModuleCat ℤ := ModuleCat.of ℤ ℤ
abbrev ModTwo : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)
abbrev T := ModuleCat.rightTensorFunctor (R := ℤ) (uM := 0) (ZMod 2)

/-- The original integer morphism is multiplication by two. -/
def double : UnitModule ⟶ UnitModule :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- Multiplication by two is monic on the original integer module. -/
instance double_mono : Mono double := by
  apply (ModuleCat.mono_iff_injective double).2
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  omega

/-- The tensor of the integer unit is the nonzero modulo-two coefficient module. -/
def tensorUnitIso : T.obj UnitModule ≅ ModTwo :=
  (ModuleCat.rightTensorFunctorNativeIso (R := ℤ) ModTwo).app UnitModule ≪≫ (λ_ ModTwo)

/-- The class of one proves that the coefficient module is nonzero. -/
theorem modTwo_not_isZero : ¬IsZero ModTwo := by
  intro h
  have hi : (𝟙 ModTwo) = 0 := h.eq_zero_of_src _
  have hv := congrArg (fun f => f (1 : ZMod 2)) hi
  have hzero : (1 : ZMod 2) = 0 := by simpa using hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hzero

/-- The explicit tensor-unit isomorphism detects a nonzero tensor source. -/
theorem tensorUnit_not_isZero : ¬IsZero (T.obj UnitModule) := by
  intro h
  exact modTwo_not_isZero (h.of_iso tensorUnitIso.symm)

/-- Tensoring the original multiplication map with modulo two gives the zero map. -/
theorem tensor_double_zero : T.map double = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro n a
  change T.map double (n ⊗ₜ[ℤ] a) = 0
  rw [ModuleCat.rightTensorFunctor_map_tmul]
  change ((2 : ℤ) • n) ⊗ₜ[ℤ] a = 0
  have ha : (2 : ℤ) • a = 0 := by
    rw [← Int.cast_smul_eq_zsmul (ZMod 2) (2 : ℤ) a]
    simp
  rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_smul, ha, TensorProduct.tmul_zero]

/-- The original monomorphism has nonzero tensor-kernel-row homology. -/
theorem double_mappedKernel_homology_not_isZero :
    ¬IsZero (T.mappedKernelShortComplex double).homology :=
  T.mappedKernel_homology_not_isZero_of_zero_map double tensor_double_zero tensorUnit_not_isZero

/-- Its kernel comparison is monic because the original kernel is zero. -/
theorem double_kernelComparison_mono : Mono (kernelComparison double T) :=
  T.mono_kernelComparison_of_mono double

/-- The same kernel comparison fails epimorphy by its nonzero mapped-row homology. -/
theorem double_kernelComparison_not_epi : ¬Epi (kernelComparison double T) := by
  intro h
  exact double_mappedKernel_homology_not_isZero
    ((T.mappedKernel_homology_isZero_iff_epi_comparison double).2 h)

/-- This tensor functor does not preserve the original multiplication map's kernel. -/
theorem not_preservesKernel_double : ¬PreservesLimit (parallelPair double 0) T :=
  T.not_preservesKernel_of_mono_zero_map double tensor_double_zero tensorUnit_not_isZero

/-- The original cokernel projection of the same multiplication map is epic. -/
abbrev quotientProjection : UnitModule ⟶ cokernel double := cokernel.π double

/-- Cokernel preservation makes the tensor of this quotient projection invertible. -/
instance tensor_quotientProjection_isIso : IsIso (T.map quotientProjection) := by
  haveI : IsIso (cokernel.π (T.map double)) := by
    rw [tensor_double_zero]
    infer_instance
  have h : T.map quotientProjection =
      cokernel.π (T.map double) ≫ (PreservesCokernel.iso T double).inv := by
    calc
      T.map quotientProjection =
          (T.map quotientProjection ≫ (PreservesCokernel.iso T double).hom) ≫
            (PreservesCokernel.iso T double).inv := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = cokernel.π (T.map double) ≫ (PreservesCokernel.iso T double).inv := by
        rw [PreservesCokernel.π_iso_hom]
  rw [h]
  infer_instance

/-- The native kernel of the original quotient projection is the original integer unit. -/
def quotientKernelIso : UnitModule ≅ kernel quotientProjection :=
  IsLimit.conePointUniqueUpToIso
    (ShortComplex.cokernelSequence_exact double).fIsKernel (kernelIsKernel quotientProjection)

/-- Tensoring that original kernel still gives a nonzero source object. -/
theorem tensor_originalQuotientKernel_not_isZero : ¬IsZero (T.obj (kernel quotientProjection)) := by
  intro h
  exact tensorUnit_not_isZero (h.of_iso (T.mapIso quotientKernelIso))

/-- The tensor quotient projection is invertible, so its target kernel is zero. -/
theorem tensor_quotientKernel_isZero : IsZero (kernel (T.map quotientProjection)) :=
  isZero_kernel_of_mono (T.map quotientProjection)

/-- The quotient-projection kernel comparison is epic by the actual right-exact tensor transport. -/
theorem quotientProjection_kernelComparison_epi : Epi (kernelComparison quotientProjection T) :=
  T.epi_kernelComparison_of_epi_of_preservesCokernel quotientProjection

/-- This epic kernel comparison is not monic because its source is nonzero and target zero. -/
theorem quotientProjection_kernelComparison_not_mono :
    ¬Mono (kernelComparison quotientProjection T) := by
  intro h
  letI := h
  apply tensor_originalQuotientKernel_not_isZero
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_mono (kernelComparison quotientProjection T)).1
  exact tensor_quotientKernel_isZero.eq_of_tgt _ _

/-- The second failure has zero mapped-row homology despite losing monicity of the kernel map. -/
theorem quotientProjection_mappedKernel_homology_isZero :
    IsZero (T.mappedKernelShortComplex quotientProjection).homology :=
  T.mappedKernel_homology_isZero_of_epi_of_preservesCokernel quotientProjection

/-- The tensor of the original kernel inclusion is not monic in this second control. -/
theorem quotientProjection_mappedKernel_f_not_mono :
    ¬Mono (T.map (kernel.ι quotientProjection)) := by
  intro h
  exact quotientProjection_kernelComparison_not_mono
    ((T.mappedKernel_mono_iff_comparison quotientProjection).1 h)

/-- The missing monicity prevents kernel preservation even though mapped-row homology vanishes. -/
theorem not_preservesKernel_quotientProjection :
    ¬PreservesLimit (parallelPair quotientProjection 0) T := by
  intro h
  exact quotientProjection_mappedKernel_f_not_mono
    ((T.preservesKernel_iff_mappedKernel quotientProjection).1 h).1

end TensorKernelIntegerControls
