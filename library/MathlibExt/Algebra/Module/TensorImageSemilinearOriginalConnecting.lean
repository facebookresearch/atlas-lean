/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearOriginalQuotients
public import MathlibExt.Algebra.Module.TensorCoefficientImageConnectingValues
public import MathlibExt.Algebra.Module.TensorCoefficientImageConnectingLifts

/-!
# Original connecting classes under actual semilinear ring transport

Let σ:R→S be an arbitrary homomorphism of commutative rings. Original
source maps i,i' and raw σ-semilinear maps β_M,β_N satisfy their source
square. Two original coefficient pairs f,g and f',g' are exact with
surjective last maps; raw a₀,a₁,a₂ satisfy both coefficient squares.
Every source/target carrier world and connecting height is independent.

The actual native semilinear kernel and image-quotient maps satisfy
\(\Psi_TD_R=D_S\kappa\). The proof transports original individual middle
and image lifts through the raw tensor squares and reuses the proved
original connecting value formula over each ring. No restriction of
scalars factory, exact base-change functor, flatness, ring-map surjectivity
or expected connecting equality is assumed.

Source: actual semilinear tensor maps, original individual lifts and
the native original connecting formula on both specified image quotients.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.TensorImageSemilinearOriginalConnecting

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearOriginalQuotients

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

/-- The actual original connecting maps satisfy the raw semilinear
square \(\Psi_T\circ D_R=D_S\circ\kappa\). Both rings, source maps,
three coefficient maps and two independent connecting heights remain
specified. Only actual original input squares are hypotheses.

Source: original individual lifts and the actual connecting value formula over each ring. -/
theorem tensorImageSemilinearOriginalConnecting_naturality
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[S] D₁) (g' : D₁ →ₗ[S] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁) (a₂ : C₂ →ₛₗ[σ] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁)
    (hi : βN.comp i = i'.comp βM) :
    (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi).comp
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) =
    (tensorImageOriginalConnecting.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i').comp
      (tensorImageSemilinearKernelMap σ i i' βM βN a₂ hi) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, z, hy, hz⟩ := tensorImageOriginalConnecting_individual_lifts f g hfg hg i x
  let y' := TensorProduct.map βM a₁ y
  let z' := tensorImageSemilinearCoefficientMap σ f f' βN a₀ a₁ hf z
  have hy' : (g'.lTensor M') y' =
      (tensorImageSemilinearKernelMap σ i i' βM βN a₂ hi x).val := by
    have hs := tensorSemilinearCoefficientSquare σ g g' βM a₁ a₂ hgt
    have hv := LinearMap.congr_fun hs y
    calc
      (g'.lTensor M') y' = TensorProduct.map βM a₂ ((g.lTensor M) y) := hv.symm
      _ = (tensorImageSemilinearKernelMap σ i i' βM βN a₂ hi x).val := by
        rw [hy, tensorImageSemilinearKernelMap_value]
  have hz' : z'.val = (i'.rTensor D₁) y' := by
    calc
      z'.val = TensorProduct.map βN a₁ z.val :=
        tensorImageSemilinearCoefficientMap_value σ f f' βN a₀ a₁ hf z
      _ = TensorProduct.map βN a₁ ((i.rTensor C₁) y) := congrArg (TensorProduct.map βN a₁) hz
      _ = (i'.rTensor D₁) y' :=
        LinearMap.congr_fun (tensorSemilinearSourceSquare σ i i' βM βN a₁ hi) y
  change tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i x) =
    tensorImageOriginalConnecting.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i'
      (tensorImageSemilinearKernelMap σ i i' βM βN a₂ hi x)
  rw [tensorImageOriginalConnecting_eq f g hfg hg i x y z hy hz,
    tensorImageSemilinearCokernelMap_mkQ]
  exact (tensorImageOriginalConnecting_eq f' g' hfg' hg' i'
    (tensorImageSemilinearKernelMap σ i i' βM βN a₂ hi x) y' z' hy' hz').symm

end MathlibExt.TensorImageSemilinearOriginalConnecting
