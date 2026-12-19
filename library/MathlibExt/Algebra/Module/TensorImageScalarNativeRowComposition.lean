/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageScalarComponentComposition
public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarNativeCoefficientMaps

/-!
# Ordered composition of actual native scalar coefficient row maps

Fix an original source i:M→N and three exact coefficient pairs with
surjective last maps. Two actual coefficient transformations satisfy
both input squares, and r annihilates all three last modules. Every
coefficient world and all original connecting heights are independent.

The native common-carrier row maps satisfy the ordered category law
\(\tau_b\circ\tau_a=\tau_{ba}\). Their three components are the actual
residual-kernel, further-cokernel and scalar-image maps. A common height
contains every source/target world and an arbitrary extra uJ. No desired
diagram, faithful reader or expected source-model isomorphism is supplied.

Source: the three earned coefficient-component composition laws and
native short-complex component extensionality.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageScalarNativeRowComposition

open CategoryTheory
open MathlibExt.TensorCoefficientImageScalarNativeCoefficientMaps
open MathlibExt.TensorCoefficientImageScalarObservedNaturality
open MathlibExt.TensorCoefficientImageScalarReadoutNaturality
open MathlibExt.TensorImageCoefficientIdentityComposition
open MathlibExt.TensorImageConnectingCokernelIdentityComposition
open MathlibExt.TensorImageScalarComponentComposition

universe uR uM uN u0 u1 u2 uH v0 v1 v2 vH w0 w1 w2 wH uJ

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
variable (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
variable (hfg : Function.Exact f g) (hg : Function.Surjective g)
variable (f' : D₀ →ₗ[R] D₁) (g' : D₁ →ₗ[R] D₂)
variable (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
variable (f'' : E₀ →ₗ[R] E₁) (g'' : E₁ →ₗ[R] E₂)
variable (hfg'' : Function.Exact f'' g'') (hg'' : Function.Surjective g'')
variable (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (a₂ : C₂ →ₗ[R] D₂)
variable (b₀ : D₀ →ₗ[R] E₀) (b₁ : D₁ →ₗ[R] E₁) (b₂ : D₂ →ₗ[R] E₂)
variable (ha : a₁.comp f = f'.comp a₀) (hga : a₂.comp g = g'.comp a₁)
variable (hb : b₁.comp f' = f''.comp b₀) (hgb : b₂.comp g' = g''.comp b₁) (i : M →ₗ[R] N)
variable (r : R) (hr : ∀ c : C₂, r • c = 0) (hr' : ∀ d : D₂, r • d = 0)
variable (hr'' : ∀ e : E₂, r • e = 0)

/-- Actual native scalar coefficient row maps preserve ordered
composition \(\tau_b\circ\tau_a=\tau_{ba}\). All three underlying
coefficient squares are earned in the common carrier containing every
world and arbitrary extra uJ.

Source: actual residual/further-cokernel/scalar-image component laws. -/
theorem tensorImageScalarNativeCoefficientMap_comp :
    tensorImageScalarNativeCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      v0, v1, v2, vH, max uJ (max wH (max w0 (max w1 w2)))}
      f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ ha hga i r hr hr' ≫
    tensorImageScalarNativeCoefficientMap.{uR, uM, uN, v0, v1, v2, vH,
      w0, w1, w2, wH, max uJ (max uH (max u0 (max u1 u2)))}
      f' g' hfg' hg' f'' g'' hfg'' hg'' b₀ b₁ b₂ hb hgb i r hr' hr'' =
    tensorImageScalarNativeCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      w0, w1, w2, wH, max uJ (max vH (max v0 (max v1 v2)))}
      f g hfg hg f'' g'' hfg'' hg'' (b₀.comp a₀) (b₁.comp a₁) (b₂.comp a₂)
        (tensorImageCoefficientSquare_comp f f' f'' a₀ a₁ b₀ b₁ ha hb)
        (tensorImageCoefficientSquare_comp g g' g'' a₁ a₂ b₁ b₂ hga hgb) i r hr hr'' := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, v0, v1, v2, vH,
        w0, w1, w2, wH} f' g' hfg' hg' f'' g'' hfg'' hg'' b₀ b₁ b₂ hb hgb i r hr' hr''
          (tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
            v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ ha hga i r hr hr' x.down) =
      tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        w0, w1, w2, wH} f g hfg hg f'' g'' hfg'' hg''
          (b₀.comp a₀) (b₁.comp a₁) (b₂.comp a₂)
          (tensorImageCoefficientSquare_comp f f' f'' a₀ a₁ b₀ b₁ ha hb)
          (tensorImageCoefficientSquare_comp g g' g'' a₁ a₂ b₁ b₂ hga hgb) i r hr hr'' x.down
    exact LinearMap.congr_fun (tensorImageScalarResidualKernelCoefficientMap_comp
      f g hfg hg f' g' hfg' hg' f'' g'' hfg'' hg''
        a₀ a₁ a₂ b₀ b₁ b₂ ha hga hb hgb i r hr hr' hr'') x.down
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, v0, v1, v2, vH,
        w0, w1, w2, wH} f' g' hfg' hg' f'' g'' hfg'' hg'' b₀ b₁ b₂ hb hgb i
          (tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
            v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ ha hga i x.down) =
      tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        w0, w1, w2, wH} f g hfg hg f'' g'' hfg'' hg''
          (b₀.comp a₀) (b₁.comp a₁) (b₂.comp a₂)
          (tensorImageCoefficientSquare_comp f f' f'' a₀ a₁ b₀ b₁ ha hb)
          (tensorImageCoefficientSquare_comp g g' g'' a₁ a₂ b₁ b₂ hga hgb) i x.down
    exact LinearMap.congr_fun (tensorImageConnectingCokernelCoefficientMap_comp
      f g hfg hg f' g' hfg' hg' f'' g'' hfg'' hg''
        a₀ a₁ a₂ b₀ b₁ b₂ ha hga hb hgb i) x.down
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change tensorImageScalarRangeCoefficientMap f' f'' b₀ b₁ hb i r
        (tensorImageScalarRangeCoefficientMap f f' a₀ a₁ ha i r x.down) =
      tensorImageScalarRangeCoefficientMap f f'' (b₀.comp a₀) (b₁.comp a₁)
        (tensorImageCoefficientSquare_comp f f' f'' a₀ a₁ b₀ b₁ ha hb) i r x.down
    exact LinearMap.congr_fun (tensorImageScalarRangeCoefficientMap_comp
      f f' f'' a₀ a₁ b₀ b₁ ha hb i r) x.down

end MathlibExt.TensorImageScalarNativeRowComposition
