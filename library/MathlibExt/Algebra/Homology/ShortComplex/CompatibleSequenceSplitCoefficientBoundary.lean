/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeQuotientSplitCoefficientEndpoints
public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceMixedSourceCoefficientSquares

/-!
# Native boundary reflection from original split coefficient endpoints

For an actual coefficient transformation α:L→L' preserving compatible
submodules, a first original retraction preserving the first submodules descends
to a split first quotient component. A third original section preserving the
third submodules descends to a split third quotient component. Native singleδ
cancellation then reflects actual quotient nonsplitting without a full natural
isomorphism or an assumption that derived singleFunctor preserves arbitrary monos.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uR v t

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  [HasDerivedCategory.{t} (ModuleCat.{v} R)]
  {L L' : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (K : CompatibleSequenceSubmodules L) (K' : CompatibleSequenceSubmodules L')
  (hL : ∀ X, (L.obj X).ShortExact) (hL' : ∀ X, (L'.obj X).ShortExact)
  (hp : ∀ X, (K.K₂ X).comap (L.obj X).f.hom = K.K₁ X)
  (hi : ∀ X, (K.K₂ X).map (L.obj X).g.hom = K.K₃ X)
  (hp' : ∀ X, (K'.K₂ X).comap (L'.obj X).f.hom = K'.K₁ X)
  (hi' : ∀ X, (K'.K₂ X).map (L'.obj X).g.hom = K'.K₃ X)
  (α : L ⟶ L')
  (h₁ : ∀ X, K.K₁ X ≤ (K'.K₁ X).comap (α.app X).τ₁.hom)
  (h₂ : ∀ X, K.K₂ X ≤ (K'.K₂ X).comap (α.app X).τ₂.hom)
  (h₃ : ∀ X, K.K₃ X ≤ (K'.K₃ X).comap (α.app X).τ₃.hom)

include h₁ h₂ h₃

/-- **An actual first coefficient retraction reflects zero of the target quotient boundary.**
For original X, take r₁:L'(X).X₁→L(X).X₁ with r₁∘α₁=id and
r₁(K'₁)⊆K₁. These original data descend to a native split first quotient
component. Genuine original exactness and structural submodule equalities earn
both quotient SES values, so target δ zero forces source δ zero without a whole-row Iso.

Source: derived here.
-/
theorem quotientCoefficient_zero_of_original_first_retraction (X : C)
    (r₁ : (L'.obj X).X₁ →ₗ[R] (L.obj X).X₁)
    (hr₁ : K'.K₁ X ≤ (K.K₁ X).comap r₁)
    (he : r₁.comp (α.app X).τ₁.hom = LinearMap.id)
    (hz : (K'.quotientRowFunctor_shortExact hL' hp' hi' X).singleδ = 0) :
    (K.quotientRowFunctor_shortExact hL hp hi X).singleδ = 0 :=
  singleDelta_eq_zero_of_split_first
    (K.quotientRowFunctor_shortExact hL hp hi X)
    (K'.quotientRowFunctor_shortExact hL' hp' hi' X)
    (compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ X)
    (nativeQuotientSplitMono (K.K₁ X) (K'.K₁ X) (α.app X).τ₁.hom r₁ (h₁ X) hr₁ he) hz

/-- **An actual third coefficient section descends zero of the source quotient boundary.**
For original X, take i₃:L'(X).X₃→L(X).X₃ with α₃∘i₃=id and
i₃(K'₃)⊆K₃. Native mapQ carries that original section to a split third
quotient component. The native boundary square then descends source δ zero
to target δ zero, with no assumption on the middle coefficient map.

Source: derived here.
-/
theorem quotientCoefficient_zero_of_original_third_section (X : C)
    (i₃ : (L'.obj X).X₃ →ₗ[R] (L.obj X).X₃)
    (hi₃ : K'.K₃ X ≤ (K.K₃ X).comap i₃)
    (he : (α.app X).τ₃.hom.comp i₃ = LinearMap.id)
    (hz : (K.quotientRowFunctor_shortExact hL hp hi X).singleδ = 0) :
    (K'.quotientRowFunctor_shortExact hL' hp' hi' X).singleδ = 0 :=
  singleDelta_eq_zero_of_split_third
    (K.quotientRowFunctor_shortExact hL hp hi X)
    (K'.quotientRowFunctor_shortExact hL' hp' hi' X)
    (compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ X)
    (nativeQuotientSplitEpi (K.K₃ X) (K'.K₃ X) (α.app X).τ₃.hom i₃ (h₃ X) hi₃ he) hz

/-- **Original first retraction and third section reflect quotient-boundary vanishing.**
For X and the actual split endpoint data above, source quotient δ is zero
iff target quotient δ is zero. The middle coefficient map need not be an
isomorphism. Only genuine original row exactness, actual compatible submodules,
and original endpoint splitting equations are assumed.

Source: derived here.
-/
theorem quotientCoefficient_zero_iff_original_split_endpoints (X : C)
    (r₁ : (L'.obj X).X₁ →ₗ[R] (L.obj X).X₁)
    (hr₁ : K'.K₁ X ≤ (K.K₁ X).comap r₁)
    (he₁ : r₁.comp (α.app X).τ₁.hom = LinearMap.id)
    (i₃ : (L'.obj X).X₃ →ₗ[R] (L.obj X).X₃)
    (hi₃ : K'.K₃ X ≤ (K.K₃ X).comap i₃)
    (he₃ : (α.app X).τ₃.hom.comp i₃ = LinearMap.id) :
    (K.quotientRowFunctor_shortExact hL hp hi X).singleδ = 0 ↔
      (K'.quotientRowFunctor_shortExact hL' hp' hi' X).singleδ = 0 :=
  ⟨quotientCoefficient_zero_of_original_third_section
      K K' hL hL' hp hi hp' hi' α h₁ h₂ h₃ X i₃ hi₃ he₃,
    quotientCoefficient_zero_of_original_first_retraction
      K K' hL hL' hp hi hp' hi' α h₁ h₂ h₃ X r₁ hr₁ he₁⟩

end CategoryTheory.ShortComplex
