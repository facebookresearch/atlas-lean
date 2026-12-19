/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorCoefficientImageSnakeInput
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.Limits

/-!
# Earned original kernel and image-cokernel charts for coefficient snake inputs

The actual image-row snake input uses the native kernel/cokernel in the
short-complex category. Its evaluation functors preserve those finite limits
and colimits. The published raw common-ULift kernel/cokernel cones therefore
identify the original tensor kernel and actual image-map range quotient with
the native endpoint objects by universal uniqueness.

No comparison isomorphism is supplied. Both charts retain the complete common
carrier, original source/coefficient worlds and actual image module values.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN u0 u1 u2 uH

namespace MathlibExt.TensorCoefficientImageRows

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} [AddCommGroup C₀] [Module R C₀]
variable {C₁ : Type u1} [AddCommGroup C₁] [Module R C₁]
variable {C₂ : Type u2} [AddCommGroup C₂] [Module R C₂]

/-- For the actual original image-row input, the raw tensor kernel ker(i_C₂)
in the fixed common carrier identifies with the native third kernel-row term.
Both kernel cones are earned; no expected endpoint isomorphism is an input.

Source: published commonULiftKernelIsLimit and native evaluation-preserved kernels. -/
def tensorImageLastKernelChart.{uR, uM, uN, u0, u1, u2, uH}
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    ModuleCat.of R (ULift.{max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))}
      (i.rTensor C₂).ker) ≅
      (tensorImageSnakeInput.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).L₀.X₃ := by
  let α := tensorImageShortComplexMapCommon.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
  exact (LinearMap.commonULiftKernelIsLimit.{uR, max uM u2, max uN u2,
    max (max uH uR) (max u0 (max u1 u2))} (i.rTensor C₂)).conePointUniqueUpToIso
    (isLimitOfHasKernelOfPreservesLimit ShortComplex.π₃ α)

/-- The native first cokernel-row term identifies with the original quotient
of range(f_N) by the actual range of the source image map t_i. The native and
raw cofork universal properties earn this chart in the same common carrier.

Source: native evaluation-preserved cokernels and published raw common-ULift cokernel cone. -/
def tensorImageFirstCokernelChart.{uR, uM, uN, u0, u1, u2, uH}
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    (tensorImageSnakeInput.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).L₃.X₁ ≅
      ModuleCat.of R (ULift.{max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))}
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range)) := by
  let α := tensorImageShortComplexMapCommon.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
  exact (isColimitOfHasCokernelOfPreservesColimit ShortComplex.π₁ α).coconePointUniqueUpToIso
    (LinearMap.commonULiftCokernelIsColimit.{uR, max uM u1, max uN u1,
      max (max uH uR) (max u0 (max u1 u2))} (tensorImageSourceMap f i))

/-- The earned kernel chart retains the actual original kernel inclusion:
k.hom followed by the native kernel-row component is the original subtype
map lifted in the fixed common carrier, with the original tensor value.

Source: native uniqueness-of-kernel-cones characteristic. -/
theorem tensorImageLastKernelChart_hom_inclusion
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    (tensorImageLastKernelChart.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).hom ≫
        (tensorImageSnakeInput.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).v₀₁.τ₃ =
      LinearMap.toCommonULiftHom.{uR, max uM u2, max uM u2,
        max (max uH uR) (max uN (max u0 (max u1 u2)))} (i.rTensor C₂).ker.subtype := by
  let α := tensorImageShortComplexMapCommon.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (LinearMap.commonULiftKernelIsLimit.{uR, max uM u2, max uN u2,
      max (max uH uR) (max u0 (max u1 u2))} (i.rTensor C₂))
    (isLimitOfHasKernelOfPreservesLimit ShortComplex.π₃ α) WalkingParallelPair.zero

/-- The earned cokernel chart retains the actual image-range quotient:
the native cokernel-row component followed by q.hom is the original quotient
projection lifted in the fixed common carrier.

Source: native uniqueness-of-cokernel-coforks characteristic. -/
theorem tensorImageFirstCokernelChart_projection_hom
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    (tensorImageSnakeInput.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).v₂₃.τ₁ ≫
        (tensorImageFirstCokernelChart.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).hom =
      LinearMap.toCommonULiftHom.{uR, max uN u1, max uN u1,
        max (max uH uR) (max uM (max u0 (max u1 u2)))} (tensorImageSourceMap f i).range.mkQ := by
  let α := tensorImageShortComplexMapCommon.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitOfHasCokernelOfPreservesColimit ShortComplex.π₁ α)
    (LinearMap.commonULiftCokernelIsColimit.{uR, max uM u1, max uN u1,
      max (max uH uR) (max u0 (max u1 u2))} (tensorImageSourceMap f i)) WalkingParallelPair.one

end MathlibExt.TensorCoefficientImageRows
