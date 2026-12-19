/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageConnectingCokernelIdentityComposition
public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarObservedNaturality

/-!
# Ordered composition of actual scalar residual and image coefficient maps

Fix an original source i:M→N and three exact coefficient pairs with
surjective last maps. Actual coefficient transformations a,b satisfy
both squares; the scalar r annihilates each last coefficient module.
Every coefficient world and original connecting height is independent.

The actual residual-kernel maps and scalar-image maps preserve ordered
composition. Their composite input squares are earned, and their values
are those of the original further and first image-quotient maps. No
desired diagram, flatness or faithful-reader conclusion is supplied.

Source: actual component values and original image/further-quotient
coefficient-map composition.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageScalarComponentComposition

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarReadoutNaturality
open MathlibExt.TensorCoefficientImageScalarObservedNaturality
open MathlibExt.TensorImageCoefficientIdentityComposition
open MathlibExt.TensorImageConnectingCokernelIdentityComposition

universe uR uM uN u0 u1 u2 uH v0 v1 v2 vH w0 w1 w2 wH

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable {D₀ : Type v0} {D₁ : Type v1} {D₂ : Type v2}
variable {E₀ : Type w0} {E₁ : Type w1} {E₂ : Type w2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]
variable [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁]
variable [AddCommGroup D₂] [Module R D₂]
variable [AddCommGroup E₀] [Module R E₀] [AddCommGroup E₁] [Module R E₁]
variable [AddCommGroup E₂] [Module R E₂]

/-- Actual residual-kernel maps preserve ordered composition
\(\phi_{\ker,b}\phi_{\ker,a}=\phi_{\ker,ba}\). Original scalar
witnesses and all three connecting heights are retained.

Source: actual residual values and original further-cokernel map composition. -/
theorem tensorImageScalarResidualKernelCoefficientMap_comp
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[R] D₁) (g' : D₁ →ₗ[R] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (f'' : E₀ →ₗ[R] E₁) (g'' : E₁ →ₗ[R] E₂)
    (hfg'' : Function.Exact f'' g'') (hg'' : Function.Surjective g'')
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (a₂ : C₂ →ₗ[R] D₂)
    (b₀ : D₀ →ₗ[R] E₀) (b₁ : D₁ →ₗ[R] E₁) (b₂ : D₂ →ₗ[R] E₂)
    (ha : a₁.comp f = f'.comp a₀) (hga : a₂.comp g = g'.comp a₁)
    (hb : b₁.comp f' = f''.comp b₀) (hgb : b₂.comp g' = g''.comp b₁) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0) (hr' : ∀ d : D₂, r • d = 0)
    (hr'' : ∀ e : E₂, r • e = 0) :
    (tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, v0, v1, v2, vH,
      w0, w1, w2, wH} f' g' hfg' hg' f'' g'' hfg'' hg'' b₀ b₁ b₂ hb hgb i r hr' hr'').comp
      (tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ ha hga i r hr hr') =
    tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      w0, w1, w2, wH} f g hfg hg f'' g'' hfg'' hg''
        (b₀.comp a₀) (b₁.comp a₁) (b₂.comp a₂)
        (tensorImageCoefficientSquare_comp f f' f'' a₀ a₁ b₀ b₁ ha hb)
        (tensorImageCoefficientSquare_comp g g' g'' a₁ a₂ b₁ b₂ hga hgb) i r hr hr'' := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, v0, v1, v2, vH,
      w0, w1, w2, wH} f' g' hfg' hg' f'' g'' hfg'' hg'' b₀ b₁ b₂ hb hgb i
        (tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
          v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ ha hga i x.val) =
    tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      w0, w1, w2, wH} f g hfg hg f'' g'' hfg'' hg''
        (b₀.comp a₀) (b₁.comp a₁) (b₂.comp a₂)
        (tensorImageCoefficientSquare_comp f f' f'' a₀ a₁ b₀ b₁ ha hb)
        (tensorImageCoefficientSquare_comp g g' g'' a₁ a₂ b₁ b₂ hga hgb) i x.val
  exact LinearMap.congr_fun (tensorImageConnectingCokernelCoefficientMap_comp
    f g hfg hg f' g' hfg' hg' f'' g'' hfg'' hg''
      a₀ a₁ a₂ b₀ b₁ b₂ ha hga hb hgb i) x.val

/-- Actual scalar-image maps preserve ordered composition
\(\phi_{\rm im,b}\phi_{\rm im,a}=\phi_{\rm im,ba}\).
Only the two original first coefficient squares are needed for this component.

Source: native scalar-image restriction and original image-quotient composition. -/
theorem tensorImageScalarRangeCoefficientMap_comp
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[R] D₁) (f'' : E₀ →ₗ[R] E₁)
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁)
    (b₀ : D₀ →ₗ[R] E₀) (b₁ : D₁ →ₗ[R] E₁)
    (ha : a₁.comp f = f'.comp a₀) (hb : b₁.comp f' = f''.comp b₀)
    (i : M →ₗ[R] N) (r : R) :
    (tensorImageScalarRangeCoefficientMap f' f'' b₀ b₁ hb i r).comp
      (tensorImageScalarRangeCoefficientMap f f' a₀ a₁ ha i r) =
    tensorImageScalarRangeCoefficientMap f f'' (b₀.comp a₀) (b₁.comp a₁)
      (tensorImageCoefficientSquare_comp f f' f'' a₀ a₁ b₀ b₁ ha hb) i r := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change tensorImageCoefficientCokernelMap f' f'' b₀ b₁ hb i
      (tensorImageCoefficientCokernelMap f f' a₀ a₁ ha i x.val) =
    tensorImageCoefficientCokernelMap f f'' (b₀.comp a₀) (b₁.comp a₁)
      (tensorImageCoefficientSquare_comp f f' f'' a₀ a₁ b₀ b₁ ha hb) i x.val
  exact LinearMap.congr_fun (tensorImageCoefficientCokernelMap_comp
    f f' f'' a₀ a₁ b₀ b₁ ha hb i) x.val

end MathlibExt.TensorImageScalarComponentComposition
