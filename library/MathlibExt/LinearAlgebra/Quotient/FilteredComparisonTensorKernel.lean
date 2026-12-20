/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.TensorKernelComparison
public import MathlibExt.Algebra.Homology.MappedKernelCoefficientNaturality
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelTargetNaturality
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionExactness

/-!
# Tensor transport and kernel errors of filtered comparisons

The original filtered-composition right row remains exact after independent-
universe tensoring, and its cokernel still identifies with the tensor of
the residual quotient. Pure-tensor projection formulas retain the original
representatives. Kernel-row homology separately measures loss of kernel
preservation of the comparison map. A coefficient map between tensor
factors gives the natural map on both kinds of comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uM uN uP uQ

namespace LinearMap

variable {R : Type uR} [CommRing R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (hF : F ≤ G.comap f) (hG : G ≤ H.comap g)
  (Q : Type uQ) [AddCommGroup Q] [Module R Q]

local notation "T" => ModuleCat.rightTensorFunctor (R := R) (uM := uM) Q
local notation "a" => ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)

/-- Tensoring the existing right row gives its three coefficient objects and maps. -/
def compositionRightTensorRow : ShortComplex (ModuleCat.{max uM uQ} R) :=
  (f.compositionRightComplex g F G H hG).map T

/-- The actual right row stays exact by native tensor right exactness. -/
theorem compositionRightTensorRow_exact :
    (f.compositionRightTensorRow g F G H hG Q).Exact := by
  letI := f.compositionRightComplex_epi_g g F G H hG
  exact ModuleCat.rightTensorFunctor_map_exact Q (f.compositionRightComplex g F G H hG)
    (f.compositionRightComplex_exact g F G H hG)

/-- The residual projection stays epic under tensor transport. -/
theorem compositionRightTensorRow_epi_g : Epi (f.compositionRightTensorRow g F G H hG Q).g := by
  letI := f.compositionRightComplex_epi_g g F G H hG
  exact ModuleCat.rightTensorFunctor_map_epi Q (f.compositionRightComplex g F G H hG).g

/-- The first map retains the original comparison on pure tensors. -/
theorem compositionRightTensorRow_f_tmul (x : f.StrictnessObstruction F G) (q : Q) :
    (f.compositionRightTensorRow g F G H hG Q).f (x ⊗ₜ[R] q) =
      f.compositionObstructionMap g F G H hG x ⊗ₜ[R] q :=
  ModuleCat.rightTensorFunctor_map_tmul Q a x q

/-- The last map retains the original residual projection on pure tensors. -/
theorem compositionRightTensorRow_g_tmul (x : (g.comp f).StrictnessObstruction F H) (q : Q) :
    (f.compositionRightTensorRow g F G H hG Q).g (x ⊗ₜ[R] q) =
      f.compositionResidualProjection g F G H x ⊗ₜ[R] q :=
  ModuleCat.rightTensorFunctor_map_tmul Q
    (ModuleCat.ofHom (f.compositionResidualProjection g F G H)) x q

/-- The existing native residual-cokernel comparison is invertible after this tensor transport. -/
theorem compositionResidualComparison_rightTensor_isIso :
    IsIso (f.compositionResidualComparison g F G H hF hG T) := by
  rw [← f.compositionResidualComparisonIso_hom g F G H hF hG T]
  infer_instance

/-- Its projection formula is the tensor of the original residual projection. -/
theorem compositionResidualComparison_rightTensor_π :
    cokernel.π (T.map a) ≫ (f.compositionResidualComparisonIso g F G H hF hG T).hom =
      T.map (ModuleCat.ofHom (f.compositionResidualProjection g F G H)) :=
  f.compositionResidualComparisonIso_π g F G H hF hG T

/-- The tensor residual chart retains an original preimage representative. -/
theorem compositionResidualComparison_rightTensor_mk
    (x : H.comap (g.comp f)) (q : Q) :
    (f.compositionResidualComparisonIso g F G H hF hG T).hom
        (cokernel.π (T.map a)
          ((Submodule.Quotient.mk x : (g.comp f).StrictnessObstruction F H) ⊗ₜ[R] q)) =
      (Submodule.Quotient.mk x : f.CompositionResidual g F G H) ⊗ₜ[R] q := by
  have h := congrArg (fun m => m
    ((Submodule.Quotient.mk x : (g.comp f).StrictnessObstruction F H) ⊗ₜ[R] q))
    (f.compositionResidualComparison_rightTensor_π g F G H hF hG Q)
  change (f.compositionResidualComparisonIso g F G H hF hG T).hom
      (cokernel.π (T.map a)
        ((Submodule.Quotient.mk x : (g.comp f).StrictnessObstruction F H) ⊗ₜ[R] q)) =
    T.map (ModuleCat.ofHom (f.compositionResidualProjection g F G H))
      ((Submodule.Quotient.mk x : (g.comp f).StrictnessObstruction F H) ⊗ₜ[R] q) at h
  rw [ModuleCat.rightTensorFunctor_map_tmul, compositionResidualProjection_mk] at h
  exact h

/-- If the original comparison is monic, its tensor-kernel error has an injectivity criterion. -/
theorem compositionComparison_rightTensor_kernelError_iff_injective [Mono a] :
    IsZero (T.mappedKernelShortComplex a).homology ↔
      Function.Injective ((f.compositionObstructionMap g F G H hG).rTensor Q) :=
  ModuleCat.rightTensor_mappedKernel_isZero_iff_injective Q a

/-- Tensor-kernel-row homology is exactly the native comparison cokernel. -/
theorem compositionComparison_rightTensor_kernelError_π :
    (T.mappedKernelShortComplex a).homologyπ ≫ (T.mappedKernelHomologyIso a).hom =
      (T.mappedKernelShortComplex a).cyclesIsoKernel.hom ≫ cokernel.π (kernelComparison a T) :=
  T.mappedKernelHomologyIso_π a

/-- Changing the coefficient module maps the native residual comparison square. -/
theorem compositionResidualComparison_rightTensor_coefficient
    {Q' : Type uQ} [AddCommGroup Q'] [Module R Q'] (q : Q →ₗ[R] Q') :
    f.compositionResidualTargetMap g F G H hG T
        (ModuleCat.rightTensorFunctor (uM := uM) Q') (ModuleCat.rightTensorCoefficientMap Q q) ≫
        f.compositionResidualComparison g F G H hF hG (ModuleCat.rightTensorFunctor (uM := uM) Q') =
      f.compositionResidualComparison g F G H hF hG T ≫
        (ModuleCat.rightTensorCoefficientMap Q q).app
          (ModuleCat.of R (f.CompositionResidual g F G H)) :=
  f.compositionResidualTargetMap_comparison g F G H hF hG T
    (ModuleCat.rightTensorFunctor (uM := uM) Q') (ModuleCat.rightTensorCoefficientMap Q q)

end LinearMap
