/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorCoefficientImageShortComplex
public import MathlibExt.Algebra.Module.CommonULiftKernelCokernelCharts

/-!
# Actual source maps between image rows in one native carrier category

The original modules M,N and three coefficient worlds stay independent. A
single common ULift height contains all of them. The published canonical raw
map lift supplies every component; the original tensor image/interchange
squares prove the two short-complex commutations and preserve down values.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN u0 u1 u2 uH

namespace MathlibExt.TensorCoefficientImageRows

open CategoryTheory

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} [AddCommGroup C₀] [Module R C₀]
variable {C₁ : Type u1} [AddCommGroup C₁] [Module R C₁]
variable {C₂ : Type u2} [AddCommGroup C₂] [Module R C₂]

/-- For original exact coefficient pair f,g with g surjective, and an actual
source map i:M→N, the image-row component and both original tensor components
form a native short-complex map in the one fixed common carrier height.
No expected diagram, flatness or source comparison isomorphism is supplied.

Source: published toCommonULiftHom and original image/tensor squares. -/
def tensorImageShortComplexMapCommon.{uR, uM, uN, u0, u1, u2, uH}
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    tensorImageShortComplex.{uR, uM, u0, u1, u2, max (max uH uR) (max uM uN)} f g hfg hg ⟶
      tensorImageShortComplex.{uR, uN, u0, u1, u2, max (max uH uR) (max uM uN)} f g hfg hg where
  τ₁ := LinearMap.toCommonULiftHom.{uR, max uM u1, max uN u1,
    max (max uH uR) (max u0 (max u1 u2))} (tensorImageSourceMap f i)
  τ₂ := LinearMap.toCommonULiftHom.{uR, max uM u1, max uN u1,
    max (max uH uR) (max u0 (max u1 u2))} (i.rTensor C₁)
  τ₃ := LinearMap.toCommonULiftHom.{uR, max uM u2, max uN u2,
    max (max uH uR) (max u0 (max u1 u2))} (i.rTensor C₂)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change (i.rTensor C₂) ((g.lTensor M) x.down) =
      (g.lTensor N) ((i.rTensor C₁) x.down)
    exact (congrArg (fun h : M ⊗[R] C₁ →ₗ[R] N ⊗[R] C₂ => h x.down)
      (tensorImageSourceMap_last_square g i)).symm

/-- The first native component reads the actual image source map on the
original down representative, retaining its target range subtype.

Source: canonical common-ULift raw map value. -/
theorem tensorImageShortComplexMapCommon_first_down
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (x : ULift.{max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))} (f.lTensor M).range) :
    ((tensorImageShortComplexMapCommon.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).τ₁ x).down = tensorImageSourceMap f i x.down := rfl

/-- The middle native component retains the original tensor source map i_C₁.
Source: canonical common-ULift raw map value. -/
theorem tensorImageShortComplexMapCommon_middle_down
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (x : ULift.{max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))} (M ⊗[R] C₁)) :
    ((tensorImageShortComplexMapCommon.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).τ₂ x).down = (i.rTensor C₁) x.down := rfl

/-- The final native component retains the original tensor source map i_C₂.
Source: canonical common-ULift raw map value. -/
theorem tensorImageShortComplexMapCommon_last_down
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (x : ULift.{max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))} (M ⊗[R] C₂)) :
    ((tensorImageShortComplexMapCommon.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).τ₃ x).down = (i.rTensor C₂) x.down := rfl

end MathlibExt.TensorCoefficientImageRows
