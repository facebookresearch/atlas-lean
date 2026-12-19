/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorAnnihilatorSemilinearReadoutNaturality
public import MathlibExt.Algebra.Module.TensorSemilinearOriginalUnitSquares

/-!
# Actual semilinear source kernels of annihilator inclusions

Keep the original ring/source/coefficient squares over σ:R→S and two
exact coefficient pairs with surjective last maps. The last coefficient
transformation is surjective, earning I_R→σI_S. An actual semilinear
ring-module map B:R→S preserves1, so it earns the ideal-inclusion square.

Native tensor mapping restricts to the actual source kernels
\(\ker(j_R\otimes\mathrm{id}_{A_R})\to_\sigma
\ker(j_S\otimes\mathrm{id}_{A_S})\). Its literal value is the tensor
map of the ideal and original connecting-cokernel maps. The annihilator
tensor readouts commute on these original kernel classes, without a
faithful reader, chart isomorphism or desired kernel comparison supplied.

Common notation: \(I_R=\operatorname{Ann}_R(C_2)\), \(A_R=T_R/\operatorname{range}D_R\),
\(\Lambda_R:I_R\to\operatorname{Hom}_R(A_R,T_R)\), and \(B_R:I_R\otimes_R A_R\to T_R\).
\(\Psi_T,\Psi_A\) are the actual original semilinear target and cokernel maps, and \(j_R:I_R\hookrightarrow R\).

Source: actual unit/inclusion squares, native semilinear tensor kernels
and the original semilinear annihilator tensor-readout square.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorAnnihilatorSemilinearSourceKernels

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearScalarReadouts
open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap
open MathlibExt.TensorSemilinearOriginalUnitSquares
open MathlibExt.TensorImageAnnihilatorTensorReadout
open MathlibExt.TensorAnnihilatorSemilinearReadoutNaturality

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
variable (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
variable (hfg : Function.Exact f g) (hg : Function.Surjective g)
variable (f' : D₀ →ₗ[S] D₁) (g' : D₁ →ₗ[S] D₂)
variable (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
variable (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
variable (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
variable (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁) (a₂ : C₂ →ₛₗ[σ] D₂)
variable (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁)
variable (hi : βN.comp i = i'.comp βM) (ha₂ : Function.Surjective a₂)
variable (B : R →ₛₗ[σ] S) (hB : B 1 = 1)

/-- The actual ideal-inclusion square earns the native semilinear
source-kernel map. The original ideals and connecting-cokernel objects
are retained, with both original connecting heights independent.

\(\kappa_I:\ker(j_R\otimes\mathrm{id}_{A_R})\to_\sigma\ker(j_S\otimes\mathrm{id}_{A_S})\).

Source: actual unit/inclusion square and native semilinear tensor-kernel restriction. -/
def annihilatorSemilinearTensorKernelMap.{uR, uS, uM, uN, vM, vN,
    u0, u1, u2, uH, v0, v1, v2, vH} :
    ((Module.annihilator R C₂).subtype.rTensor
      (((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i).range)).ker →ₛₗ[σ]
    ((Module.annihilator S D₂).subtype.rTensor
      (((f'.lTensor N').range ⧸ (tensorImageSourceMap f' i').range) ⧸
        (tensorImageOriginalConnecting.{uS, vM, vN, v0, v1, v2, vH}
          f' g' hfg' hg' i').range)).ker :=
  tensorImageSemilinearKernelMap σ (Module.annihilator R C₂).subtype
    (Module.annihilator S D₂).subtype (coefficientSemilinearAnnihilatorMap σ a₂ ha₂) B
    (tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
      u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
        i i' βM βN a₀ a₁ a₂ hf hgt hi)
    (semilinearOriginalAnnihilatorInclusion_square σ B hB a₂ ha₂)

/-- The source-kernel comparison keeps the literal tensor value
\(\kappa_I(x)_{\rm val}=(\iota_\sigma\otimes\Psi_A)(x_{\rm val})\).
Neither a tensor isomorphism nor an expected kernel map is an input.

\(\kappa_I(x)_{\rm val}=(\iota_\sigma\otimes\Psi_A)(x_{\rm val})\).

Source: native semilinear tensor-kernel restriction values. -/
theorem annihilatorSemilinearTensorKernelMap_value
    (x : ((Module.annihilator R C₂).subtype.rTensor
      (((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i).range)).ker) :
    (annihilatorSemilinearTensorKernelMap.{uR, uS, uM, uN, vM, vN,
      u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
        i i' βM βN a₀ a₁ a₂ hf hgt hi ha₂ B hB x).val =
    TensorProduct.map (coefficientSemilinearAnnihilatorMap σ a₂ ha₂)
      (tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
        u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
          i i' βM βN a₀ a₁ a₂ hf hgt hi) x.val := rfl

/-- The actual tensor readouts commute on the original source-kernel
classes: \(\Psi_TB_R(x)=B_S(\kappa_I(x))\). Both ideal inclusions,
original connecting quotients and independent heights remain specified.

\(\Psi_TB_R(x_{\rm val})=B_S((\kappa_Ix)_{\rm val})\).

Source: the proved semilinear tensor-readout square and native kernel-map values. -/
theorem annihilatorSemilinearTensorKernelReadout_naturality
    (x : ((Module.annihilator R C₂).subtype.rTensor
      (((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i).range)).ker) :
    tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi
      (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i x.val) =
    tensorImageAnnihilatorTensorReadout.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i'
      (annihilatorSemilinearTensorKernelMap.{uR, uS, uM, uN, vM, vN,
        u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
          i i' βM βN a₀ a₁ a₂ hf hgt hi ha₂ B hB x).val := by
  rw [annihilatorSemilinearTensorKernelMap_value]
  exact LinearMap.congr_fun (tensorImageAnnihilatorTensorReadout_semilinear_naturality σ
    f g hfg hg f' g' hfg' hg' i i' βM βN a₀ a₁ a₂ hf hgt hi ha₂) x.val

end MathlibExt.TensorAnnihilatorSemilinearSourceKernels
