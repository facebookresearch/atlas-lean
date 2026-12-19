/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageCoefficientIdentityComposition
public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarReadoutNaturality

/-!
# Identity and composition of actual original connecting cokernel maps

Fix an original source i:M→N and three exact coefficient pairs with
surjective last maps. Two original coefficient transformations a and b
satisfy both input squares. Each pair has its own independent coefficient
worlds and connecting height. The actual target maps induce further
quotient maps \(\bar\phi_a:T/\operatorname{range}D\to
T'/\operatorname{range}D'\), with containment earned from original
connecting naturality.

Identity coefficients give the identity further quotient map; ordered
composition gives \(\bar\phi_b\circ\bar\phi_a=\bar\phi_{ba}\).
The literal original quotients and connecting representatives survive
these laws. No desired diagram, exact functor or faithful reader is assumed.

Source: actual original quotient values, earned composite input squares,
and identity/composition of the original image-quotient coefficient maps.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageConnectingCokernelIdentityComposition

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarReadoutNaturality
open MathlibExt.TensorImageCoefficientIdentityComposition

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

/-- Identity coefficients and the same original connecting height induce
identity on \(T/\operatorname{range}D\). The original exactness and last
surjectivity witnesses are unchanged; no quotient comparison is supplied.

Source: actual further quotient values and original image-quotient identity. -/
theorem tensorImageConnectingCokernelCoefficientMap_id
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      u0, u1, u2, uH} f g hfg hg f g hfg hg
        LinearMap.id LinearMap.id LinearMap.id (by simp) (by simp) i = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i).range.mkQ_surjective x
  simp only [tensorImageConnectingCokernelCoefficientMap_mkQ,
    tensorImageCoefficientCokernelMap_id, LinearMap.id_apply]

/-- Two actual coefficient transformations preserve ordered composition
on the specified further connecting cokernels. Both composite input
squares are earned from the original squares, and each of the three
connecting maps retains its own independent height.

Source: actual further quotient values and original target-map composition. -/
theorem tensorImageConnectingCokernelCoefficientMap_comp
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[R] D₁) (g' : D₁ →ₗ[R] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (f'' : E₀ →ₗ[R] E₁) (g'' : E₁ →ₗ[R] E₂)
    (hfg'' : Function.Exact f'' g'') (hg'' : Function.Surjective g'')
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (a₂ : C₂ →ₗ[R] D₂)
    (b₀ : D₀ →ₗ[R] E₀) (b₁ : D₁ →ₗ[R] E₁) (b₂ : D₂ →ₗ[R] E₂)
    (ha : a₁.comp f = f'.comp a₀) (hga : a₂.comp g = g'.comp a₁)
    (hb : b₁.comp f' = f''.comp b₀) (hgb : b₂.comp g' = g''.comp b₁) (i : M →ₗ[R] N) :
    (tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, v0, v1, v2, vH,
      w0, w1, w2, wH} f' g' hfg' hg' f'' g'' hfg'' hg'' b₀ b₁ b₂ hb hgb i).comp
      (tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ ha hga i) =
    tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      w0, w1, w2, wH} f g hfg hg f'' g'' hfg'' hg''
        (b₀.comp a₀) (b₁.comp a₁) (b₂.comp a₂)
        (tensorImageCoefficientSquare_comp f f' f'' a₀ a₁ b₀ b₁ ha hb)
        (tensorImageCoefficientSquare_comp g g' g'' a₁ a₂ b₁ b₂ hga hgb) i := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i).range.mkQ_surjective x
  simp only [LinearMap.comp_apply, tensorImageConnectingCokernelCoefficientMap_mkQ]
  have hs := tensorImageCoefficientCokernelMap_comp f f' f'' a₀ a₁ b₀ b₁ ha hb i
  exact congrArg (tensorImageOriginalConnecting.{uR, uM, uN, w0, w1, w2, wH}
    f'' g'' hfg'' hg'' i).range.mkQ (LinearMap.congr_fun hs y)

end MathlibExt.TensorImageConnectingCokernelIdentityComposition
