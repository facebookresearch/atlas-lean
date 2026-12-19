/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorCoefficientImageOriginalCharts

/-!
# Actual original connecting maps for image-corrected coefficient rows

The original tensor kernel ker(i_C₂) and quotient of range(f_N) by the actual
source-image range have earned native endpoint charts. Transport the native
snake boundary through those charts, then read down through the canonical
ULift module equivalences. This constructs an actual linear map on original
tensor classes, with no supplied boundary equality or chart isomorphism.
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

/-- For original exact f,g, surjective g and source map i, transport the native
boundary by the earned original kernel/image-cokernel charts. The resulting
native hom retains original endpoint carriers in the one common height.

Source: native snake δ and the two earned original endpoint charts. -/
def tensorImageNativeConnectingHom.{uR, uM, uN, u0, u1, u2, uH}
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    ModuleCat.of R (ULift.{max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))}
      (i.rTensor C₂).ker) ⟶
      ModuleCat.of R (ULift.{max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))}
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range)) :=
  (tensorImageLastKernelChart.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).hom ≫
    (tensorImageSnakeInput.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).δ ≫
      (tensorImageFirstCokernelChart.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).hom

/-- The original connecting linear map has domain the actual tensor kernel
ker(i_C₂) and codomain the actual image-map range quotient. Canonical up/down
coordinates read the transported native boundary on original elements.

Source: native ModuleCat hom and ULift.moduleEquiv, with earned endpoint charts. -/
def tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    (i.rTensor C₂).ker →ₗ[R] ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :=
  (ULift.moduleEquiv :
    ULift.{max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))}
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ≃ₗ[R]
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range)).toLinearMap.comp
    ((tensorImageNativeConnectingHom.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).hom.comp
      (ULift.moduleEquiv :
        ULift.{max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))}
          (i.rTensor C₂).ker ≃ₗ[R] (i.rTensor C₂).ker).symm.toLinearMap)

/-- The raw original boundary is the exact down readout of the native
transported boundary on the original lifted element, D(x)=down(D↑(up(x))).

Source: canonical ULift.moduleEquiv and the actual native hom carrier. -/
theorem tensorImageOriginalConnecting_value (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (x : (i.rTensor C₂).ker) :
    tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i x =
      ((tensorImageNativeConnectingHom.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i) (ULift.up x)).down := rfl

/-- Lifting the actual original boundary gives exactly its native transported
hom, not merely an assumed comparison. Both source and target use the complete
common height containing the original ring/source/coefficient worlds.

Source: canonical up/down readout of the original linear map. -/
theorem tensorImageOriginalConnecting_lift (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    LinearMap.toCommonULiftHom.{uR, max uM u2, max uN u1,
        max (max uH uR) (max u0 (max u1 u2))}
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) =
      tensorImageNativeConnectingHom.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  cases x
  rfl

end MathlibExt.TensorCoefficientImageRows
