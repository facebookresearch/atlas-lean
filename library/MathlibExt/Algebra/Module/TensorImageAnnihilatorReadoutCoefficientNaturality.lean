/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageAnnihilatorReadoutLinearFamily
public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarReadoutNaturality

/-!
# Actual coefficient naturality of annihilator readout families

Fix an original source i:M→N and two exact coefficient pairs f,g and
f',g' with their last maps surjective. The actual a₀,a₁,a₂ satisfy both
coefficient squares, and the two connecting heights and coefficient
worlds are independent. Let I and I' be the native annihilator ideals of
the last coefficient modules, and Λ,Λ' the actual scalar readout families.

A specified containment I≤I' suffices for the literal family square
\(\phi\Lambda(r)=\Lambda'(r)\bar\phi\). Native surjectivity of the last
coefficient map a₂ earns this containment when available; no desired
readout square, kernel comparison, or faithful-reader outcome is assumed.

Source: native annihilator transport, original coefficient naturality of
the scalar readouts, and native ideal-submodule inclusion.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageAnnihilatorReadoutCoefficientNaturality

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarReadoutNaturality
open MathlibExt.TensorImageAnnihilatorReadoutLinearFamily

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

/-- Under actual coefficient squares and the minimal native ideal
containment I≤I', the readout families satisfy
\(\phi\circ\Lambda(r)=\Lambda'(r)\circ\bar\phi\).
Both original cokernel objects, scalar representatives and connecting
heights remain specified.

Source: actual scalar-readout naturality and native ideal inclusion. -/
theorem tensorImageAnnihilatorReadoutFamily_coefficient_naturality
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[R] D₁) (g' : D₁ →ₗ[R] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (a₂ : C₂ →ₗ[R] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁) (i : M →ₗ[R] N)
    (hI : Module.annihilator R C₂ ≤ Module.annihilator R D₂)
    (r : Module.annihilator R C₂) :
    (tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i).comp
      (tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i r) =
    (tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, v0, v1, v2, vH}
      f' g' hfg' hg' i (Submodule.inclusion hI r)).comp
      (tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i) := by
  exact tensorImageConnectingScalarReadout_coefficient_naturality
    f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i r.val
      (Module.mem_annihilator.mp r.property)
      (Module.mem_annihilator.mp (hI r.property))

/-- If the actual last coefficient map a₂ is surjective, it earns I≤I'
and hence the same original readout-family square. No ring-map
surjectivity, faithful tensor reader, or expected quotient comparison
is used.

Source: native linear-map annihilator transport and the proved minimal family square. -/
theorem tensorImageAnnihilatorReadoutFamily_coefficient_naturality_of_surjective
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[R] D₁) (g' : D₁ →ₗ[R] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (a₂ : C₂ →ₗ[R] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁) (i : M →ₗ[R] N)
    (ha₂ : Function.Surjective a₂) (r : Module.annihilator R C₂) :
    (tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i).comp
      (tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i r) =
    (tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, v0, v1, v2, vH}
      f' g' hfg' hg' i (Submodule.inclusion (a₂.annihilator_le_of_surjective ha₂) r)).comp
      (tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i) := by
  exact tensorImageAnnihilatorReadoutFamily_coefficient_naturality
    f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i (a₂.annihilator_le_of_surjective ha₂) r

end MathlibExt.TensorImageAnnihilatorReadoutCoefficientNaturality
