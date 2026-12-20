/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonMonoConnecting
public import MathlibExt.Algebra.Category.ModuleCat.MixedUniverseRightTensor
public import MathlibExtTest.Algebra.Category.ModuleCat.TensorKernelIntegerControls
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# A nonzero Mod 4 to Mod 2 comparison connecting class

Start with multiplication by two on the integers. First tensor with `ZMod 4`, then with
`ZMod 2`. The intermediate kernel is `ZMod 2`, while its inclusion is killed by the second
tensor functor. The second kernel comparison is therefore zero with nonzero source. The signed
connecting map is monic and has a class whose explicit multiplicative readout is one.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace ModFourModTwoComparisonConnecting

abbrev U := TensorKernelIntegerControls.UnitModule
abbrev double := TensorKernelIntegerControls.double
abbrev M₂ : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)
abbrev M₄ : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 4)
abbrev F := ModuleCat.rightTensorFunctor (R := ℤ) (uM := 0) (ZMod 4)
abbrev G := ModuleCat.rightTensorFunctor (R := ℤ) (uM := 0) (ZMod 2)

/-- The order-two subgroup of modulo four is parametrized by zero and two. -/
def twoIntoFourAdd : ZMod 2 →+ ZMod 4 where
  toFun a := if a = 0 then 0 else 2
  map_zero' := by simp
  map_add' a b := by fin_cases a <;> fin_cases b <;> decide

/-- The order-two subgroup map is an integer-linear morphism. -/
def twoIntoFour : M₂ ⟶ M₄ := ModuleCat.ofHom twoIntoFourAdd.toIntLinearMap

/-- Multiplication by two on modulo four has exactly the order-two subgroup as kernel. -/
def fourDouble : M₄ ⟶ M₄ :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4))

/-- The order-two subgroup map is injective. -/
instance twoIntoFour_mono : Mono twoIntoFour :=
  (ModuleCat.mono_iff_injective twoIntoFour).2 (by decide)

/-- The explicit subgroup and multiplication maps form a short complex. -/
def fourKernelRow : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk twoIntoFour fourDouble (by
    apply ModuleCat.hom_ext
    ext a
    fin_cases a <;> norm_num [twoIntoFour, twoIntoFourAdd, fourDouble])

/-- The explicit modulo-four row is exact. -/
theorem fourKernelRow_exact : fourKernelRow.Exact :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact fourKernelRow).2 (by decide)

/-- The order-two subgroup is the chosen categorical kernel of multiplication by two. -/
def fourKernelIso : M₂ ≅ kernel fourDouble :=
  fourKernelRow_exact.fIsKernel.conePointUniqueUpToIso (kernelIsKernel fourDouble)

/-- Inclusion after the subgroup chart is the concrete zero-or-two map. -/
theorem fourKernelIso_ι : fourKernelIso.hom ≫ kernel.ι fourDouble = twoIntoFour :=
  fourKernelRow_exact.fIsKernel.conePointUniqueUpToIso_hom_comp
    (kernelIsKernel fourDouble) WalkingParallelPair.zero

/-- The first tensor functor sends the integer unit to modulo four through the tensor unitor. -/
def tensorUnitFourIso : F.obj U ≅ M₄ := ModuleCat.isoMk (TensorProduct.lid ℤ (ZMod 4))

/-- The unit chart evaluates an elementary tensor by integer scalar multiplication. -/
theorem tensorUnitFourIso_tmul (n : ℤ) (a : ZMod 4) :
    tensorUnitFourIso.hom (n ⊗ₜ[ℤ] a) = n • a := by
  change TensorProduct.lid ℤ (ZMod 4) (n ⊗ₜ[ℤ] a) = n • a
  simp

/-- Tensoring integer multiplication by two gives the modulo-four multiplication map. -/
theorem tensorUnitFourIso_double :
    F.map double ≫ tensorUnitFourIso.hom = tensorUnitFourIso.hom ≫ fourDouble := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro n a
  change tensorUnitFourIso.hom (F.map double (n ⊗ₜ[ℤ] a)) =
    fourDouble (tensorUnitFourIso.hom (n ⊗ₜ[ℤ] a))
  rw [ModuleCat.rightTensorFunctor_map_tmul]
  simp [tensorUnitFourIso_tmul, double, TensorKernelIntegerControls.double,
    fourDouble, smul_smul]

/-- The kernel after the first tensor functor is explicitly modulo two. -/
def intermediateKernelIso : kernel (F.map double) ≅ M₂ :=
  kernel.mapIso (f := F.map double) fourDouble tensorUnitFourIso tensorUnitFourIso
    tensorUnitFourIso_double ≪≫ fourKernelIso.symm

/-- The inverse kernel chart retains the original order-two subgroup inclusion. -/
theorem intermediateKernelIso_inv_ι :
    intermediateKernelIso.inv ≫ kernel.ι (F.map double) =
      twoIntoFour ≫ tensorUnitFourIso.inv := by
  change fourKernelIso.hom ≫
      (kernel.map fourDouble (F.map double) tensorUnitFourIso.inv tensorUnitFourIso.inv _) ≫
        kernel.ι (F.map double) = twoIntoFour ≫ tensorUnitFourIso.inv
  rw [Category.assoc, kernel.lift_ι, ← Category.assoc, fourKernelIso_ι]

/-- Tensoring the order-two subgroup inclusion with modulo two kills it. -/
theorem tensor_twoIntoFour_zero : G.map twoIntoFour = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro a q
  rw [ModuleCat.rightTensorFunctor_map_tmul]
  fin_cases a
  · simp [twoIntoFour, twoIntoFourAdd]
  · change (2 : ZMod 4) ⊗ₜ[ℤ] q = 0
    have h₂ : (2 : ZMod 4) = (2 : ℤ) • (1 : ZMod 4) := by norm_num
    have hq : (2 : ℤ) • q = 0 := by
      rw [← Int.cast_smul_eq_zsmul (ZMod 2) (2 : ℤ) q]
      norm_num
    rw [h₂, TensorProduct.smul_tmul, hq,
      TensorProduct.tmul_zero]

/-- The second tensor functor kills the entire intermediate kernel inclusion. -/
theorem tensor_intermediateKernel_ι_zero : G.map (kernel.ι (F.map double)) = 0 := by
  apply (cancel_epi (G.map intermediateKernelIso.inv)).1
  rw [← G.map_comp, intermediateKernelIso_inv_ι, G.map_comp,
    tensor_twoIntoFour_zero, zero_comp]
  simp only [comp_zero]

/-- The second kernel comparison is the zero morphism. -/
theorem secondComparison_zero : kernelComparison (F.map double) G = 0 := by
  apply (cancel_mono (kernel.ι (G.map (F.map double)))).1
  rw [kernelComparison_comp_ι, tensor_intermediateKernel_ι_zero, zero_comp]

/-- The unit elementary tensor in modulo-two self-tensor is nonzero. -/
theorem tensorModTwo_unit_ne_zero :
    (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 2) ≠ 0 := by
  intro h
  have hm := congrArg (LinearMap.mul' ℤ (ZMod 2)) h
  norm_num at hm

/-- A nonzero elementary tensor is transported to the mapped intermediate kernel. -/
def intermediateTensorClass : G.obj (kernel (F.map double)) :=
  (G.mapIso intermediateKernelIso).inv ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 2))

/-- The transported intermediate tensor class is nonzero. -/
theorem intermediateTensorClass_ne_zero : intermediateTensorClass ≠ 0 := by
  intro h
  have hm := congrArg (G.mapIso intermediateKernelIso).hom h
  have ht : (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 2) = 0 := by
    simpa [intermediateTensorClass] using hm
  exact tensorModTwo_unit_ne_zero ht

/-- The zero second comparison identifies its kernel with its nonzero source. -/
def secondComparisonKernelIso :
    kernel (kernelComparison (F.map double) G) ≅ G.obj (kernel (F.map double)) :=
  kernelIsoOfEq secondComparison_zero ≪≫ kernelZeroIsoSource

/-- The zero-comparison kernel chart is its original kernel inclusion. -/
theorem secondComparisonKernelIso_hom :
    secondComparisonKernelIso.hom = kernel.ι (kernelComparison (F.map double) G) := by
  simp [secondComparisonKernelIso, kernelZeroIsoSource_hom]

/-- This is a concrete nonzero class in the kernel of the second comparison. -/
def connectingKernelClass : kernel (kernelComparison (F.map double) G) :=
  secondComparisonKernelIso.inv intermediateTensorClass

/-- Inclusion of the connecting-kernel class is the chosen intermediate tensor class. -/
theorem connectingKernelClass_ι :
    (kernel.ι (kernelComparison (F.map double) G)) connectingKernelClass =
      intermediateTensorClass := by
  rw [← secondComparisonKernelIso_hom]
  simpa [connectingKernelClass] using congrArg (fun q => q intermediateTensorClass)
    secondComparisonKernelIso.inv_hom_id

/-- The connecting-kernel class does not vanish. -/
theorem connectingKernelClass_ne_zero : connectingKernelClass ≠ 0 := by
  intro h
  apply intermediateTensorClass_ne_zero
  rw [← connectingKernelClass_ι, h, map_zero]

/-- The signed connecting map takes the concrete class to a nonzero comparison error. -/
theorem connectingClass_ne_zero :
    F.kernelComparisonConnectingMap G double connectingKernelClass ≠ 0 := by
  letI : Mono (F.kernelComparisonConnectingMap G double) :=
    F.kernelComparisonConnectingMap_mono_of_mono G double
  have hinj := (ModuleCat.mono_iff_injective
    (F.kernelComparisonConnectingMap G double)).1 inferInstance
  intro h
  apply connectingKernelClass_ne_zero
  apply hinj
  simpa only [map_zero] using h

/-- The target readout first identifies the monic-source cokernel and then multiplies tensors. -/
def connectingReadout : G.obj (cokernel (kernelComparison double F)) ⟶ M₂ :=
  G.map (F.kernelComparisonMonoCokernelIso double).hom ≫
    (G.mapIso intermediateKernelIso).hom ≫ ModuleCat.ofHom (LinearMap.mul' ℤ (ZMod 2))

/-- The signed connecting class has readout one; the negative sign is retained before modulo two. -/
theorem connectingReadout_class :
    connectingReadout (F.kernelComparisonConnectingMap G double connectingKernelClass) = 1 := by
  have hc := congrArg (fun q => q connectingKernelClass)
    (F.kernelComparisonConnectingMap_mono_chart G double)
  have hi : (G.mapIso intermediateKernelIso).hom intermediateTensorClass =
      (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 2) := by
    simpa [intermediateTensorClass] using congrArg
      (fun q => q ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 2)))
      (G.mapIso intermediateKernelIso).inv_hom_id
  change LinearMap.mul' ℤ (ZMod 2)
    ((G.mapIso intermediateKernelIso).hom
      (G.map (F.kernelComparisonMonoCokernelIso double).hom
        (F.kernelComparisonConnectingMap G double connectingKernelClass))) = 1
  rw [hc, connectingKernelClass_ι, map_neg, hi, map_neg]
  norm_num

/-- The complete connecting morphism is nonzero. -/
theorem connectingMap_ne_zero : F.kernelComparisonConnectingMap G double ≠ 0 := by
  intro h
  apply connectingClass_ne_zero
  rw [h]
  rfl

/-- The first cokernel-error map is zero under the two original-monomorphism charts. -/
theorem firstCokernelErrorMap_zero : (F.kernelComparisonErrorComposition G double).f = 0 := by
  apply (cancel_mono ((F ⋙ G).kernelComparisonMonoCokernelIso double).hom).1
  rw [F.kernelComparisonErrorComposition_mono_charts, secondComparison_zero,
    comp_zero, zero_comp]

/-- The nonzero signed connecting morphism is invertible; no target isomorphism is supplied. -/
theorem connectingMap_isIso : IsIso (F.kernelComparisonConnectingMap G double) :=
  (F.kernelComparisonConnectingMap_isIso_iff G double).2
    ⟨F.kernelComparisonRightKernelMap_zero_of_mono G double, firstCokernelErrorMap_zero⟩

/-- The final cokernel-error map is invertible while the connecting error is nonzero. -/
theorem lastCokernelErrorMap_isIso : IsIso (F.kernelComparisonErrorComposition G double).g := by
  let S := F.kernelComparisonErrorComposition G double
  have hS : S.Exact := F.kernelComparisonErrorComposition_exact G double
  letI : Mono S.g := (S.exact_iff_mono firstCokernelErrorMap_zero).1 hS
  letI : Epi S.g := F.kernelComparisonErrorComposition_epi_g G double
  exact isIso_of_mono_of_epi S.g

end ModFourModTwoComparisonConnecting
