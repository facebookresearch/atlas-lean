/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorSemilinearOriginalUnitSquares
public import MathlibExt.Algebra.Module.TensorImageAnnihilatorNativeConnectingReadout
public import MathlibExt.Algebra.Module.TensorImageSemilinearScalarReadouts

/-!
# Actual semilinear naturality of annihilator native target readouts

Keep the original semilinear source/coefficient squares over σ:R→S,
exact coefficient pairs with surjective last maps, and a surjective
last coefficient transformation. Their actual connecting maps are D_R,D_S,
with original image targets T_R,T_S and coefficient ideals I_R,I_S.

For an actual unit-preserving semilinear map B:R→S, the ideal inclusion
square is earned. Original connecting naturality then gives the first
coefficient square for D_R,D_S. The native image-quotient comparison for
those data commutes with the actual annihilator target readouts η_R,η_S:
\(\Psi_T\eta_R=\eta_S\Psi_{\rm native}\).
The proof retains original quotient and tensor-unit values, with no
chart isomorphism, flatness or faithful reader supplied.

Common notation: \(I_R=\operatorname{Ann}_R(C_2)\), \(A_R=T_R/\operatorname{range}D_R\),
\(\Lambda_R:I_R\to\operatorname{Hom}_R(A_R,T_R)\), and \(B_R:I_R\otimes_R A_R\to T_R\).
\(\eta_R\) is the earned native target readout and \(\delta_R\) the derived connecting map for \(j_R,D_R,q_{D_R}\).

Source: actual original connecting and inclusion squares, native
semilinear quotient values and the earned tensor-unit square.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorAnnihilatorNativeTargetSemilinearNaturality

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearOriginalConnecting
open MathlibExt.TensorImageSemilinearScalarReadouts
open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap
open MathlibExt.TensorSemilinearOriginalUnitSquares
open MathlibExt.TensorImageAnnihilatorNativeConnectingReadout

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

/-- The original further quotient projections satisfy the actual
semilinear coefficient square \(\Psi_A q_{D_R}=q_{D_S}\Psi_T\).
It is the original quotient-map value equation, with no desired
connecting comparison assumed.

\(\Psi_Aq_{D_R}=q_{D_S}\Psi_T\).

Source: actual semilinear further quotient values. -/
theorem annihilatorDerivedQuotient_semilinear_square :
    (tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
      u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
        i i' βM βN a₀ a₁ a₂ hf hgt hi).comp
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mkQ =
    (tensorImageOriginalConnecting.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i').range.mkQ.comp
      (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi) := by
  apply LinearMap.ext
  intro y
  exact tensorImageSemilinearConnectingCokernelMap_mkQ σ
    f g hfg hg f' g' hfg' hg' i i' βM βN a₀ a₁ a₂ hf hgt hi y

/-- The actual native target readouts satisfy
\(\Psi_T\eta_R=\eta_S\Psi_{\rm native}\) for the derived coefficient
pair D,q_D and the ideal inclusions. Both semilinear input squares are
earned from original connecting naturality and the actual unit map B.

\(\Psi_T\eta_R=\eta_S\Psi_{\rm native}\).

Source: original quotient representatives and the native tensor-unit square. -/
theorem tensorImageAnnihilatorNativeTargetReadout_semilinear_naturality :
    (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi).comp
      (tensorImageAnnihilatorNativeTargetReadout.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) =
    (tensorImageAnnihilatorNativeTargetReadout.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i').comp
      (tensorImageSemilinearCokernelMap σ
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i)
        (tensorImageOriginalConnecting.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i')
        (Module.annihilator R C₂).subtype (Module.annihilator S D₂).subtype
        (coefficientSemilinearAnnihilatorMap σ a₂ ha₂) B
        (tensorImageSemilinearKernelMap σ i i' βM βN a₂ hi)
        (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi)
        (tensorImageSemilinearOriginalConnecting_naturality σ
          f g hfg hg f' g' hfg' hg' i i' βM βN a₀ a₁ a₂ hf hgt hi)
        (semilinearOriginalAnnihilatorInclusion_square σ B hB a₂ ha₂)) := by
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (tensorImageSourceMap
    (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i)
    (Module.annihilator R C₂).subtype).range.mkQ_surjective y
  simp only [LinearMap.comp_apply, tensorImageSemilinearCokernelMap_mkQ,
    tensorImageAnnihilatorNativeTargetReadout_mkQ, tensorImageSemilinearCoefficientMap_value]
  have hs := semilinearOriginalTensorUnit_square σ B hB
    (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi)
  exact (LinearMap.congr_fun hs z.val).symm

end MathlibExt.TensorAnnihilatorNativeTargetSemilinearNaturality
