/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearOriginalConnecting

/-!
# Actual semilinear maps on original connecting kernels

Keep an arbitrary ring map σ:R→S, two original source maps and raw
semilinear source/coefficient squares. Both original coefficient pairs
are exact with surjective last maps. Their native connecting maps D_R,D_S
have independent carrier worlds and independent common lift heights.

The earned square Ψ_TD_R=D_Sκ restricts κ to an actual semilinear map
\(\ker D_R\to_\sigma\ker D_S\). Original zero classes map to zero;
a nonzero target value D_Sκ(x) therefore certifies a nonzero original
D_R(x). No comparison isomorphism or faithful-reader hypothesis is used.

Source: actual original semilinear connecting naturality and native
semilinear kernel restriction.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageSemilinearConnectingKernels

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearOriginalConnecting

universe uR uS uM uN vM vN u0 u1 u2 uH v0 v1 v2 vH

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
variable (σ : R →+* S)
variable {M : Type uM} {N : Type uN} {M' : Type vM} {N' : Type vN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable {D₀ : Type v0} {D₁ : Type v1} {D₂ : Type v2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]
variable [AddCommGroup D₀] [Module S D₀] [AddCommGroup D₁] [Module S D₁]
variable [AddCommGroup D₂] [Module S D₂]

/-- The actual original input squares earn
\(\ker D_R\to_\sigma\ker D_S\). The map is the restriction of the
specified tensor-kernel map κ, with containment proved by original
connecting naturality and no expected kernel comparison supplied.

Source: actual connecting square and native semilinear restriction. -/
def tensorImageSemilinearConnectingKernelMap.{uR, uS, uM, uN, vM, vN,
    u0, u1, u2, uH, v0, v1, v2, vH}
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[S] D₁) (g' : D₁ →ₗ[S] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁) (a₂ : C₂ →ₛₗ[σ] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁)
    (hi : βN.comp i = i'.comp βM) :
    (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).ker →ₛₗ[σ]
      (tensorImageOriginalConnecting.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i').ker :=
  (tensorImageSemilinearKernelMap σ i i' βM βN a₂ hi).restrict (by
    intro x hx
    have hs := tensorImageSemilinearOriginalConnecting_naturality σ
      f g hfg hg f' g' hfg' hg' i i' βM βN a₀ a₁ a₂ hf hgt hi
    have hv := LinearMap.congr_fun hs x
    exact hv.symm.trans (by rw [LinearMap.comp_apply, hx, map_zero]))

/-- The actual connecting-kernel map keeps its original class value
\(\kappa_D(x)_{\rm val}=\kappa(x_{\rm val})\). Both source and target
connecting kernels and their auxiliary heights remain specified.

Source: native semilinear restriction value. -/
theorem tensorImageSemilinearConnectingKernelMap_value
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[S] D₁) (g' : D₁ →ₗ[S] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁) (a₂ : C₂ →ₛₗ[σ] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁)
    (hi : βN.comp i = i'.comp βM)
    (x : (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).ker) :
    (tensorImageSemilinearConnectingKernelMap.{uR, uS, uM, uN, vM, vN,
      u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
        i i' βM βN a₀ a₁ a₂ hf hgt hi x).val =
      tensorImageSemilinearKernelMap σ i i' βM βN a₂ hi x.val := rfl

end MathlibExt.TensorImageSemilinearConnectingKernels
