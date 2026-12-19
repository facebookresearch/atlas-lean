/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageAnnihilatorTensorReadout
public import MathlibExt.Algebra.Module.TensorImageAnnihilatorReadoutCoefficientNaturality

/-!
# Actual coefficient naturality of annihilator tensor readouts

Keep an original source i:M→N and two exact coefficient pairs f,g and
f',g' with surjective last maps. Actual a₀,a₁,a₂ satisfy both coefficient
squares. Let I,I' be the native last-coefficient annihilator ideals and
A,A' the specified original connecting cokernels. Carrier worlds and
both original connecting heights remain independent.

Under the minimal original ideal containment I≤I', the tensor readouts
satisfy \(\phi B=B'(\iota\otimes\bar\phi)\). The comparison uses native
tensor mapping and actual original coefficient maps. Surjectivity of
a₂ earns the ideal containment when available; no desired tensor square,
faithful reader, flatness or expected comparison is assumed.

Source: actual readout-family coefficient naturality and native tensor
map/lift values on original pure tensors.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageAnnihilatorTensorCoefficientNaturality

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarReadoutNaturality
open MathlibExt.TensorImageAnnihilatorTensorReadout
open MathlibExt.TensorImageAnnihilatorReadoutLinearFamily
open MathlibExt.TensorImageAnnihilatorReadoutCoefficientNaturality

universe uR uM uN u0 u1 u2 uH v0 v1 v2 vH

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable {D₀ : Type v0} {D₁ : Type v1} {D₂ : Type v2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]
variable [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁]
variable [AddCommGroup D₂] [Module R D₂]

/-- Actual coefficient squares and the minimal native ideal containment
earn the tensor-readout square \(\phi B=B'(\iota\otimes\bar\phi)\).
Its pure values are the actual family square, with both original
connecting cokernels and their independent heights retained.

Source: proved family naturality and native tensor map/lift evaluation. -/
theorem tensorImageAnnihilatorTensorReadout_coefficient_naturality
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[R] D₁) (g' : D₁ →ₗ[R] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (a₂ : C₂ →ₗ[R] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁) (i : M →ₗ[R] N)
    (hI : Module.annihilator R C₂ ≤ Module.annihilator R D₂) :
    (tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i).comp
      (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) =
    (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, v0, v1, v2, vH} f' g' hfg' hg' i).comp
      (TensorProduct.map (Submodule.inclusion hI)
        (tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
          v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i)) := by
  apply TensorProduct.ext
  intro r z
  have hs := tensorImageAnnihilatorReadoutFamily_coefficient_naturality
    f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i hI r
  have hv := LinearMap.congr_fun hs z
  simpa only [LinearMap.comp_apply, tensorImageAnnihilatorTensorReadout,
    TensorProduct.lift.tmul, TensorProduct.map_tmul] using hv

end MathlibExt.TensorImageAnnihilatorTensorCoefficientNaturality
