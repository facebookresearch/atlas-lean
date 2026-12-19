/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorCoefficientImageSourceMaps
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.ULift

/-!
# Original image-corrected coefficient rows in a native common carrier

The original coefficient maps f,g are exact and g is surjective. For an
arbitrary source module M, the actual range of id_M⊗f embeds in M⊗C₁ and the
map id_M⊗g surjects onto M⊗C₂. The earned exact row is transported through
native ULift.moduleEquiv into one explicitly chosen carrier height.

The raw modules and coefficient worlds remain independent. No flatness,
expected exact row or supplied comparison isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM u0 u1 u2 uH

namespace MathlibExt.TensorCoefficientImageRows

open CategoryTheory

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {C₀ : Type u0} [AddCommGroup C₀] [Module R C₀]
variable {C₁ : Type u1} [AddCommGroup C₁] [Module R C₁]
variable {C₂ : Type u2} [AddCommGroup C₂] [Module R C₂]

/-- Fix original exact f:C₀→C₁, surjective g:C₁→C₂ and arbitrary M. The actual
range/final tensor row becomes a native short complex in carrier height
max(uH,uR,uM,u0,u1,u2), using the canonical down/up module equivalences.

Source: native ModuleCat.shortComplexOfConj and the earned image-row zero composite. -/
def tensorImageShortComplex.{uR, uM, u0, u1, u2, uH}
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    ShortComplex (ModuleCat.{max (max uH uR) (max uM (max u0 (max u1 u2)))} R) :=
  ModuleCat.shortComplexOfConj
    (ULift.moduleEquiv : ULift.{max (max uH uR) (max uM (max u0 (max u1 u2)))}
      (f.lTensor M).range ≃ₗ[R] (f.lTensor M).range)
    (ULift.moduleEquiv : ULift.{max (max uH uR) (max uM (max u0 (max u1 u2)))}
      (M ⊗[R] C₁) ≃ₗ[R] M ⊗[R] C₁)
    (ULift.moduleEquiv : ULift.{max (max uH uR) (max uM (max u0 (max u1 u2)))}
      (M ⊗[R] C₂) ≃ₗ[R] M ⊗[R] C₂)
    (f.lTensor M).range.subtype (g.lTensor M) (tensorImageRow_comp_zero f g hfg hg)

/-- The first native map retains the original actual image subtype value:
its down readout is exactly x.down.val, with no replaced representative.

Source: canonical ULift.moduleEquiv and the original image inclusion. -/
theorem tensorImageShortComplex_first_down (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (x : ULift.{max (max uH uR) (max uM (max u0 (max u1 u2)))} (f.lTensor M).range) :
    ((tensorImageShortComplex.{uR, uM, u0, u1, u2, uH} f g hfg hg).f x).down = x.down.val := rfl

/-- The final native map retains the actual original tensor coefficient:
its down readout is g_M(x.down), in the original final tensor module.

Source: canonical ULift.moduleEquiv and the original coefficient tensor map. -/
theorem tensorImageShortComplex_last_down (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (x : ULift.{max (max uH uR) (max uM (max u0 (max u1 u2)))} (M ⊗[R] C₁)) :
    ((tensorImageShortComplex.{uR, uM, u0, u1, u2, uH} f g hfg hg).g x).down =
      (g.lTensor M) x.down := rfl

/-- Original image-row exactness, subtype injectivity and coefficient tensor
surjectivity earn short exactness of the actual lifted native short complex.
No original tensor-left-injectivity or Flat hypothesis is assumed.

Source: native ModuleCat.shortComplexOfConj_shortExact and original raw image-row results. -/
theorem tensorImageShortComplex_shortExact (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (tensorImageShortComplex.{uR, uM, u0, u1, u2, uH} f g hfg hg).ShortExact := by
  simpa [tensorImageShortComplex] using
    (ModuleCat.shortComplexOfConj_shortExact
      (ULift.moduleEquiv : ULift.{max (max uH uR) (max uM (max u0 (max u1 u2)))}
        (f.lTensor M).range ≃ₗ[R] (f.lTensor M).range)
      (ULift.moduleEquiv : ULift.{max (max uH uR) (max uM (max u0 (max u1 u2)))}
        (M ⊗[R] C₁) ≃ₗ[R] M ⊗[R] C₁)
      (ULift.moduleEquiv : ULift.{max (max uH uR) (max uM (max u0 (max u1 u2)))}
        (M ⊗[R] C₂) ≃ₗ[R] M ⊗[R] C₂)
      (f.lTensor M).range.subtype (g.lTensor M)
      (tensorImageRow_exact f g hfg hg) (tensorImageRow_first_injective f)
      (tensorImageRow_last_surjective g hg))

end MathlibExt.TensorCoefficientImageRows
