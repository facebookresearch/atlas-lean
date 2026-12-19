/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientSemilinearAnnihilatorMap
public import MathlibExt.Algebra.Module.TensorImageAnnihilatorTensorReadout

/-!
# Semilinear naturality of the actual annihilator readout families

Keep an arbitrary ring map σ:R→S, two original exact coefficient pairs
with surjective last maps, and the actual semilinear source/coefficient
squares. Let I_R,I_S be their native coefficient annihilators, A_R,A_S
their original connecting cokernels, and T_R,T_S the specified targets.
The actual last coefficient map is surjective, earning I_R→σI_S.

The original readout families satisfy
\(\Psi_T\Lambda_R(r)=\Lambda_S(\iota_\sigma r)\Psi_A\).
Their tensor readouts satisfy the corresponding native tensor square
\(\Psi_TB_R=B_S(\iota_\sigma\otimes\Psi_A)\).
All ring/module worlds and connecting heights are independent, with no
ring-map surjectivity, flatness or faithful-reader premise supplied.

Common notation: \(I_R=\operatorname{Ann}_R(C_2)\), \(A_R=T_R/\operatorname{range}D_R\),
\(\Lambda_R:I_R\to\operatorname{Hom}_R(A_R,T_R)\), and \(B_R:I_R\otimes_R A_R\to T_R\).
\(\Psi_T,\Psi_A\) are the actual original semilinear target and cokernel maps, and \(j_R:I_R\hookrightarrow R\).

Source: actual semilinear scalar-readout naturality, earned coefficient
ideal membership and native tensor lift/map values.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorAnnihilatorSemilinearReadoutNaturality

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearScalarReadouts
open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap
open MathlibExt.TensorImageAnnihilatorReadoutLinearFamily
open MathlibExt.TensorImageAnnihilatorTensorReadout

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

/-- Actual source/coefficient squares earn the semilinear family square
\(\Psi_T\Lambda_R(r)=\Lambda_S(\iota_\sigma r)\Psi_A\).
The target ideal element is provided by the actual surjective coefficient
map, with no expected ideal or quotient comparison assumed.

\(\Psi_T\Lambda_R(r)=\Lambda_S(\iota_\sigma r)\Psi_A\).

Source: actual semilinear scalar-readout naturality and native ideal membership. -/
theorem tensorImageAnnihilatorReadoutFamily_semilinear_naturality
    (r : Module.annihilator R C₂) :
    (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi).comp
      (tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i r) =
    (tensorImageAnnihilatorReadoutFamily.{uS, vM, vN, v0, v1, v2, vH}
      f' g' hfg' hg' i' (coefficientSemilinearAnnihilatorMap σ a₂ ha₂ r)).comp
      (tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
        u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
          i i' βM βN a₀ a₁ a₂ hf hgt hi) := by
  exact tensorImageSemilinearConnectingScalarReadout_naturality σ
    f g hfg hg f' g' hfg' hg' i i' βM βN a₀ a₁ a₂ hf hgt hi r.val
      (Module.mem_annihilator.mp r.property)
      (Module.mem_annihilator.mp (coefficientSemilinearAnnihilatorMap σ a₂ ha₂ r).property)

/-- The same actual input squares earn the native semilinear tensor
square \(\Psi_TB_R=B_S(\iota_\sigma\otimes\Psi_A)\).
Both original connecting quotients and their independent heights remain
specified, with no faithful-reader or desired tensor-square hypothesis.

\(\Psi_TB_R=B_S(\iota_\sigma\otimes\Psi_A)\).

Source: the proved family square and native semilinear tensor lift/map values. -/
theorem tensorImageAnnihilatorTensorReadout_semilinear_naturality :
    (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi).comp
      (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) =
    (tensorImageAnnihilatorTensorReadout.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i').comp
      (TensorProduct.map (coefficientSemilinearAnnihilatorMap σ a₂ ha₂)
        (tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
          u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
            i i' βM βN a₀ a₁ a₂ hf hgt hi)) := by
  apply TensorProduct.ext'
  intro r z
  have hv := LinearMap.congr_fun
    (tensorImageAnnihilatorReadoutFamily_semilinear_naturality σ
      f g hfg hg f' g' hfg' hg' i i' βM βN a₀ a₁ a₂ hf hgt hi ha₂ r) z
  simpa only [LinearMap.comp_apply, tensorImageAnnihilatorTensorReadout,
    TensorProduct.lift.tmul, TensorProduct.map_tmul] using hv

end MathlibExt.TensorAnnihilatorSemilinearReadoutNaturality
