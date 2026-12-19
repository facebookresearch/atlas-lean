/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorCoefficientImageOriginalConnecting
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Original individual lift values of the actual coefficient connecting map

For an original tensor-kernel class x, choose an individual middle lift y
with g_M(y)=x.val, and an actual image element z with z.val=i_C₁(y). Native
snake δ_eq, with the earned original endpoint charts, gives the raw value
D(x)=[z] in the actual source-image range quotient.

No global linear section, projectivity, comparison isomorphism or desired
boundary equality is supplied. The native rank-one test uses the original
scalar ring in the already fixed common carrier containing its universe.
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

/-- For the original exact coefficient pair f,g and source i, an actual
x∈ker(i_C₂), individual y with g_M(y)=x.val and actual image z with
z.val=i_C₁(y), the raw boundary is D(x)=q(z). The sign and original quotient
representative are earned from native δ_eq, not assumed as a chart result.

Source: native snake lift formula and the earned original kernel/cokernel characteristics. -/
theorem tensorImageOriginalConnecting_eq
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (x : (i.rTensor C₂).ker) (y : M ⊗[R] C₁) (z : (f.lTensor N).range)
    (hy : (g.lTensor M) y = x.val) (hz : z.val = (i.rTensor C₁) y) :
    tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i x =
      (tensorImageSourceMap f i).range.mkQ z := by
  let S := tensorImageSnakeInput.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
  let K := tensorImageLastKernelChart.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
  let Q := tensorImageFirstCokernelChart.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
  let a := LinearMap.toCommonULiftHom.{uR, uR, max uM u2,
    max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))}
    (LinearMap.toSpanSingleton R (i.rTensor C₂).ker x)
  let b := LinearMap.toCommonULiftHom.{uR, uR, max uM u1,
    max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))}
    (LinearMap.toSpanSingleton R (M ⊗[R] C₁) y)
  let c := LinearMap.toCommonULiftHom.{uR, uR, max uN u1,
    max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))}
    (LinearMap.toSpanSingleton R (f.lTensor N).range z)
  let a' := a ≫ K.hom
  have h₂ : b ≫ S.L₁.g = a' ≫ S.v₀₁.τ₃ := by
    change b ≫ S.L₁.g = (a ≫ K.hom) ≫ S.v₀₁.τ₃
    rw [Category.assoc, tensorImageLastKernelChart_hom_inclusion]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply ULift.ext
    change (g.lTensor M) (r.down • y) = r.down • x.val
    rw [map_smul, hy]
  have h₁ : c ≫ S.L₂.f = b ≫ S.v₁₂.τ₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply ULift.ext
    change r.down • z.val = (i.rTensor C₁) (r.down • y)
    rw [map_smul, hz]
  have he := S.δ_eq a' b c h₂ h₁
  have ht : a ≫ tensorImageNativeConnectingHom.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i = c ≫ LinearMap.toCommonULiftHom.{uR, max uN u1, max uN u1,
        max (max uH uR) (max uM (max u0 (max u1 u2)))}
        (tensorImageSourceMap f i).range.mkQ := by
    calc
      _ = (a' ≫ S.δ) ≫ Q.hom := by
        simp only [a', tensorImageNativeConnectingHom, Category.assoc]
      _ = (c ≫ S.v₂₃.τ₁) ≫ Q.hom := congrArg (fun q => q ≫ Q.hom) he
      _ = _ := by rw [Category.assoc, tensorImageFirstCokernelChart_projection_hom]
  have ha : a (ULift.up (1 : R)) = ULift.up x := by
    apply ULift.ext
    change (LinearMap.toSpanSingleton R (i.rTensor C₂).ker x) 1 = x
    exact LinearMap.toSpanSingleton_apply_one R (i.rTensor C₂).ker x
  have hc : c (ULift.up (1 : R)) = ULift.up z := by
    apply ULift.ext
    change (LinearMap.toSpanSingleton R (f.lTensor N).range z) 1 = z
    exact LinearMap.toSpanSingleton_apply_one R (f.lTensor N).range z
  have hv := congrArg (fun q => (q (ULift.up (1 : R))).down) ht
  change ((tensorImageNativeConnectingHom.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i) (a (ULift.up (1 : R)))).down =
      ((LinearMap.toCommonULiftHom.{uR, max uN u1, max uN u1,
        max (max uH uR) (max uM (max u0 (max u1 u2)))}
        (tensorImageSourceMap f i).range.mkQ) (c (ULift.up (1 : R)))).down at hv
  rw [ha, hc] at hv
  change ((tensorImageNativeConnectingHom.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i) (ULift.up x)).down = (tensorImageSourceMap f i).range.mkQ z at hv
  exact (tensorImageOriginalConnecting_value.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i x).trans hv

end MathlibExt.TensorCoefficientImageRows
