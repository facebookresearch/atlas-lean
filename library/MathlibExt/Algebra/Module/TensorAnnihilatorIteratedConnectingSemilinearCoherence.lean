/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorAnnihilatorSemilinearSourceKernels
public import MathlibExt.Algebra.Module.TensorImageAnnihilatorNativeConnectingReadout

/-!
# Original iterated connecting coherence under semilinear annihilator transport

Keep the actual source/coefficient squares over an arbitrary ring map
σ:R→S, two exact last-surjective coefficient pairs, a surjective last
coefficient transformation, and an actual unit-preserving semilinear
ring-module map B:R→S. Write D_R,D_S for the original connecting maps,
A_R,A_S for their native cokernels, and j_R,j_S for the native coefficient
annihilator inclusions.

The derived coefficient pairs D,q_D are exact. Their native connecting
maps have two further independent heights. Reading their values through
η_R,η_S gives the actual semilinear coherence square on the original
tensor kernels of j_R,j_S. Its proof uses the earned tensor-readout
identifications and their actual semilinear source-kernel naturality.
No chart isomorphism, expected iterated equality, flatness or faithful
reader is supplied.

Common notation: \(I_R=\operatorname{Ann}_R(C_2)\), \(A_R=T_R/\operatorname{range}D_R\),
\(\Lambda_R:I_R\to\operatorname{Hom}_R(A_R,T_R)\), and \(B_R:I_R\otimes_R A_R\to T_R\).
\(\eta_R\) is the earned native target readout and \(\delta_R\) the derived connecting map for \(j_R,D_R,q_{D_R}\).

Source: original annihilator native connecting readouts, the actual
semilinear ideal/source-kernel maps and tensor-readout naturality.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorAnnihilatorIteratedConnectingSemilinearCoherence

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageAnnihilatorDerivedCoefficientRow
open MathlibExt.TensorImageAnnihilatorNativeConnectingReadout
open MathlibExt.TensorAnnihilatorSemilinearSourceKernels

universe uR uS uM uN vM vN u0 u1 u2 uH v0 v1 v2 vH uV vV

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

/-- The actual iterated native connecting readouts satisfy
\(\Psi_T\eta_R\delta_{j_R,D_R,q_R}(x)=
\eta_S\delta_{j_S,D_S,q_S}(\kappa_Ix)\).
All original and derived connecting heights are independent, and the
source class is the specified original annihilator tensor-kernel class.

\(\Psi_T\eta_R\delta_R(x)=\eta_S\delta_S(\kappa_Ix)\) at independent original and derived heights.

Source: the two earned native readout identifications and actual kernel-readout naturality. -/
theorem annihilatorIteratedConnectingReadout_semilinear_coherence
    (x : ((Module.annihilator R C₂).subtype.rTensor
      (((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i).range)).ker) :
    tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi
      (tensorImageAnnihilatorNativeTargetReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i
        (tensorImageOriginalConnecting.{uR, uR, uR, max uM u2, max uN u1, max uN u1, uV}
          (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i)
          (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mkQ
          (tensorImageOriginalConnecting_rangeQuotient_exact f g hfg hg i)
          (tensorImageOriginalConnecting_rangeQuotient_surjective f g hfg hg i)
          (Module.annihilator R C₂).subtype x)) =
    tensorImageAnnihilatorNativeTargetReadout.{uS, vM, vN, v0, v1, v2, vH}
      f' g' hfg' hg' i'
      (tensorImageOriginalConnecting.{uS, uS, uS, max vM v2, max vN v1, max vN v1, vV}
        (tensorImageOriginalConnecting.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i')
        (tensorImageOriginalConnecting.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i').range.mkQ
        (tensorImageOriginalConnecting_rangeQuotient_exact f' g' hfg' hg' i')
        (tensorImageOriginalConnecting_rangeQuotient_surjective f' g' hfg' hg' i')
        (Module.annihilator S D₂).subtype
        (annihilatorSemilinearTensorKernelMap.{uR, uS, uM, uN, vM, vN,
          u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
            i i' βM βN a₀ a₁ a₂ hf hgt hi ha₂ B hB x)) := by
  have hr := LinearMap.congr_fun
    (tensorImageAnnihilatorNativeConnectingReadout_eq.{uR, uM, uN, u0, u1, u2, uH, uV}
      f g hfg hg i) x
  have hs := LinearMap.congr_fun
    (tensorImageAnnihilatorNativeConnectingReadout_eq.{uS, vM, vN, v0, v1, v2, vH, vV}
      f' g' hfg' hg' i')
    (annihilatorSemilinearTensorKernelMap.{uR, uS, uM, uN, vM, vN,
      u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
        i i' βM βN a₀ a₁ a₂ hf hgt hi ha₂ B hB x)
  exact (congrArg (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi) hr).trans
    ((annihilatorSemilinearTensorKernelReadout_naturality σ
      f g hfg hg f' g' hfg' hg' i i' βM βN a₀ a₁ a₂ hf hgt hi ha₂ B hB x).trans hs.symm)

end MathlibExt.TensorAnnihilatorIteratedConnectingSemilinearCoherence
