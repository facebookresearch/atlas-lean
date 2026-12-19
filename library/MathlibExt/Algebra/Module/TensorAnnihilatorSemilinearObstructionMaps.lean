/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorAnnihilatorSemilinearReadoutNaturality

/-!
# Actual semilinear obstruction maps of annihilator tensor readouts

Keep an arbitrary ring map σ:R→S, two original exact coefficient pairs
with surjective last maps and actual semilinear source/coefficient squares.
The last coefficient transformation is surjective, earning the native
ideal map I_R→σI_S. The tensor-readout square Ψ_TB_R=B_S(ι⊗Ψ_A) is proved.

Native restrictions and quotient mapping therefore give the actual maps
\(\ker B_R\to_\sigma\ker B_S\) and
\(T_R/\operatorname{range}B_R\to_\sigma T_S/\operatorname{range}B_S\).
Every original tensor, target quotient and connecting height is retained.
No flatness, faithful reader or expected obstruction isomorphism is supplied.

Common notation: \(I_R=\operatorname{Ann}_R(C_2)\), \(A_R=T_R/\operatorname{range}D_R\),
\(\Lambda_R:I_R\to\operatorname{Hom}_R(A_R,T_R)\), and \(B_R:I_R\otimes_R A_R\to T_R\).

Source: actual semilinear tensor-readout naturality and native kernel
restriction and Submodule.mapQ constructors.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.TensorAnnihilatorSemilinearObstructionMaps

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearScalarReadouts
open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap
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

/-- The actual tensor-readout square earns the semilinear map
\(\ker B_R\to_\sigma\ker B_S\). Its value is the original tensor map
of the native ideal and connecting-cokernel maps.

\(K_B:\ker B_R\to_\sigma\ker B_S\), induced by the actual tensor comparison.

Source: actual tensor-readout naturality and native semilinear kernel restriction. -/
def annihilatorSemilinearTensorReadoutKernelMap.{uR, uS, uM, uN, vM, vN,
    u0, u1, u2, uH, v0, v1, v2, vH} :
    (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).ker →ₛₗ[σ]
    (tensorImageAnnihilatorTensorReadout.{uS, vM, vN, v0, v1, v2, vH}
      f' g' hfg' hg' i').ker :=
  (TensorProduct.map (coefficientSemilinearAnnihilatorMap σ a₂ ha₂)
    (tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
      u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
        i i' βM βN a₀ a₁ a₂ hf hgt hi)).restrict (by
    intro x hx
    have hs := tensorImageAnnihilatorTensorReadout_semilinear_naturality σ
      f g hfg hg f' g' hfg' hg' i i' βM βN a₀ a₁ a₂ hf hgt hi ha₂
    exact (LinearMap.congr_fun hs x).symm.trans (by rw [LinearMap.comp_apply, hx, map_zero]))

/-- The actual readout-kernel map retains the literal tensor comparison
value, with the original source kernel and target kernel unchanged.

\(K_B(x)_{\rm val}=(\iota_\sigma\otimes\Psi_A)(x_{\rm val})\).

Source: native semilinear restriction evaluation. -/
theorem annihilatorSemilinearTensorReadoutKernelMap_value
    (x : (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).ker) :
    (annihilatorSemilinearTensorReadoutKernelMap.{uR, uS, uM, uN, vM, vN,
      u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
        i i' βM βN a₀ a₁ a₂ hf hgt hi ha₂ x).val =
    TensorProduct.map (coefficientSemilinearAnnihilatorMap σ a₂ ha₂)
      (tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
        u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
          i i' βM βN a₀ a₁ a₂ hf hgt hi) x.val := rfl

/-- The actual tensor-readout square earns the semilinear map of its
native cokernel quotients. Range containment follows from original
tensor representatives, with no supplied expected cokernel comparison.

\(C_B:T_R/\operatorname{range}B_R\to_\sigma T_S/\operatorname{range}B_S\).

Source: actual tensor-readout naturality and native Submodule.mapQ. -/
def annihilatorSemilinearTensorReadoutCokernelMap.{uR, uS, uM, uN, vM, vN,
    u0, u1, u2, uH, v0, v1, v2, vH} :
    ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range →ₛₗ[σ]
    ((f'.lTensor N').range ⧸ (tensorImageSourceMap f' i').range) ⧸
      (tensorImageAnnihilatorTensorReadout.{uS, vM, vN, v0, v1, v2, vH}
        f' g' hfg' hg' i').range :=
  (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mapQ
    (tensorImageAnnihilatorTensorReadout.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i').range
    (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi) (by
      rintro y ⟨x, rfl⟩
      refine ⟨TensorProduct.map (coefficientSemilinearAnnihilatorMap σ a₂ ha₂)
        (tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
          u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
            i i' βM βN a₀ a₁ a₂ hf hgt hi) x, ?_⟩
      exact (LinearMap.congr_fun (tensorImageAnnihilatorTensorReadout_semilinear_naturality σ
        f g hfg hg f' g' hfg' hg' i i' βM βN a₀ a₁ a₂ hf hgt hi ha₂) x).symm)

/-- The actual readout-cokernel map sends the specified original class
[y] to [Ψ_T(y)]. Both native readout-range quotients remain unchanged.

\(C_B([y])=[\Psi_T(y)]\) in the specified tensor-readout cokernel.

Source: native semilinear quotient-map evaluation. -/
theorem annihilatorSemilinearTensorReadoutCokernelMap_mkQ
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :
    annihilatorSemilinearTensorReadoutCokernelMap.{uR, uS, uM, uN, vM, vN,
      u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
        i i' βM βN a₀ a₁ a₂ hf hgt hi ha₂
          ((tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH}
            f g hfg hg i).range.mkQ y) =
    (tensorImageAnnihilatorTensorReadout.{uS, vM, vN, v0, v1, v2, vH}
      f' g' hfg' hg' i').range.mkQ
        (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi y) := rfl

end MathlibExt.TensorAnnihilatorSemilinearObstructionMaps
