/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.MixedUniverseRightTensor
public import MathlibExt.Algebra.Homology.MappedKernelMonomorphisms

/-!
# Tensor kernel comparisons and mapped-row homology

The mixed-universe right tensor functor gives a mapped kernel row and a
homology chart to its kernel-comparison cokernel. Pure-tensor formulas
describe the two row maps and the comparison inclusion. At an original
monomorphism, kernel preservation is equivalent to injectivity of its
tensored map. At an original epimorphism, the comparison is epic by right
exactness, while its invertibility is detected by the tensored kernel inclusion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uM uQ

namespace ModuleCat

variable {R : Type uR} [CommRing R]
  (Q : Type uQ) [AddCommGroup Q] [Module R Q]
  {M N : ModuleCat.{uM} R} (f : M ⟶ N)

local notation "T" => rightTensorFunctor (R := R) (uM := uM) Q
local notation "S" => T.mappedKernelShortComplex f

/-- The first mapped-kernel row map tensors the original kernel inclusion. -/
theorem rightTensor_mappedKernel_f_tmul (k : kernel f) (q : Q) :
    S.f (k ⊗ₜ[R] q) = kernel.ι f k ⊗ₜ[R] q :=
  rightTensorFunctor_map_tmul Q (kernel.ι f) k q

/-- The second mapped-kernel row map tensors the original morphism. -/
theorem rightTensor_mappedKernel_g_tmul (m : M) (q : Q) :
    S.g (m ⊗ₜ[R] q) = f m ⊗ₜ[R] q :=
  rightTensorFunctor_map_tmul Q f m q

/-- The native comparison includes a pure tensor as the tensor of its original kernel value. -/
theorem rightTensor_kernelComparison_tmul (k : kernel f) (q : Q) :
    kernel.ι (T.map f) (kernelComparison f T (k ⊗ₜ[R] q)) =
      kernel.ι f k ⊗ₜ[R] q := by
  have h := congrArg (fun a => a (k ⊗ₜ[R] q)) (kernelComparison_comp_ι f T)
  simpa only [ModuleCat.comp_apply, rightTensorFunctor_map_tmul] using h

/-- The tensor-row homology chart has the native comparison-cokernel projection. -/
@[reassoc]
theorem rightTensor_mappedKernel_homology_π :
    S.homologyπ ≫ (T.mappedKernelHomologyIso f).hom =
      S.cyclesIsoKernel.hom ≫ cokernel.π (kernelComparison f T) :=
  T.mappedKernelHomologyIso_π f

/-- At a monomorphism, zero tensor-row homology is equivalent to tensor-map injectivity. -/
theorem rightTensor_mappedKernel_isZero_iff_injective [Mono f] :
    IsZero S.homology ↔ Function.Injective (f.hom.rTensor Q) :=
  (T.mappedKernel_homology_isZero_iff_mono_map f).trans
    (ModuleCat.mono_iff_injective (T.map f))

/-- At a monomorphism, tensor preservation of the kernel has the same injectivity criterion. -/
theorem rightTensor_preservesKernel_at_mono_iff_injective [Mono f] :
    PreservesLimit (parallelPair f 0) T ↔ Function.Injective (f.hom.rTensor Q) :=
  (T.preservesKernel_at_mono_iff_mono_map f).trans
    (ModuleCat.mono_iff_injective (T.map f))

/-- Tensor comparison is epic at every original epimorphism, without a flatness assumption. -/
theorem rightTensor_kernelComparison_epi [Epi f] : Epi (kernelComparison f T) :=
  T.epi_kernelComparison_of_epi_of_preservesCokernel f

/-- At an epimorphism, kernel comparison is invertible exactly
when the inclusion stays injective. -/
theorem rightTensor_kernelComparison_of_epi_iff_injective [Epi f] :
    IsIso (kernelComparison f T) ↔ Function.Injective ((kernel.ι f).hom.rTensor Q) :=
  (T.isIso_kernelComparison_of_epi_iff_mono f).trans
    (ModuleCat.mono_iff_injective (T.map (kernel.ι f)))

/-- Tensor-row homology vanishes at epimorphisms by right exactness. -/
theorem rightTensor_mappedKernel_isZero_of_epi [Epi f] : IsZero S.homology :=
  T.mappedKernel_homology_isZero_of_epi_of_preservesCokernel f

/-- A monomorphism sent to zero with nonzero tensor source has nonzero comparison-error homology. -/
theorem rightTensor_homology_not_isZero_of_mono_zero_map [Mono f]
    (hf : T.map f = 0) (hM : ¬IsZero (T.obj M)) : ¬IsZero S.homology :=
  T.mappedKernel_homology_not_isZero_of_zero_map f hf hM

/-- The same concrete tensor failure prevents preservation of the original kernel. -/
theorem rightTensor_not_preservesKernel_of_mono_zero_map [Mono f]
    (hf : T.map f = 0) (hM : ¬IsZero (T.obj M)) :
    ¬PreservesLimit (parallelPair f 0) T :=
  T.not_preservesKernel_of_mono_zero_map f hf hM

end ModuleCat
