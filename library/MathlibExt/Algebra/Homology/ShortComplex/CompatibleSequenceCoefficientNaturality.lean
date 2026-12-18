/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceFunctorExactnessDelta

/-!
# Actual coefficient transformations of original kernel and quotient sequence functors

Let α:L→L' be an actual transformation between original short-complex functors,
and K,K' compatible original submodule data. The three containments
Kᵢ(X)⊆αᵢ(X)⁻¹K'ᵢ(X) are exactly what native restriction and mapQ need.
They give actual natural transformations of the kernel and quotient row
functors. Original α naturality and native representative identities prove
naturality, with no expected coefficient comparison or functorial δ premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uR v

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  {L L' : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (K : CompatibleSequenceSubmodules L) (K' : CompatibleSequenceSubmodules L')
  (α : L ⟶ L')
  (h₁ : ∀ X, K.K₁ X ≤ (K'.K₁ X).comap (α.app X).τ₁.hom)
  (h₂ : ∀ X, K.K₂ X ≤ (K'.K₂ X).comap (α.app X).τ₂.hom)
  (h₃ : ∀ X, K.K₃ X ≤ (K'.K₃ X).comap (α.app X).τ₃.hom)

/-- **An actual coefficient transformation restricts to an original kernel-row component.**
For α:L→L', K,K' and the three necessary actual containments hᵢ(X),
restrict the original α(X).τᵢ to Kᵢ(X)→K'ᵢ(X). The original two α(X)
row squares give the restricted row map, without assuming exactness or a
coefficient functor isomorphism.

Source: derived here.
-/
def compatibleKernelCoefficientApp (X : C) : K.kernelRow X ⟶ K'.kernelRow X where
  τ₁ := ModuleCat.ofHom ((α.app X).τ₁.hom.restrict (h₁ X))
  τ₂ := ModuleCat.ofHom ((α.app X).τ₂.hom.restrict (h₂ X))
  τ₃ := ModuleCat.ofHom ((α.app X).τ₃.hom.restrict (h₃ X))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f x) (α.app X).comm₁₂
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f x) (α.app X).comm₂₃

/-- **An actual coefficient transformation descends to an original quotient-row component.**
For the same α,K,K',hᵢ(X), native mapQ of α(X).τᵢ gives the actual
original quotient-row map. Its original component squares are proved on native
quotient representatives and contain no expected model or exactness assumption.

Source: derived here.
-/
def compatibleQuotientCoefficientApp (X : C) : K.quotientRow X ⟶ K'.quotientRow X where
  τ₁ := ModuleCat.ofHom ((K.K₁ X).mapQ (K'.K₁ X) (α.app X).τ₁.hom (h₁ X))
  τ₂ := ModuleCat.ofHom ((K.K₂ X).mapQ (K'.K₂ X) (α.app X).τ₂.hom (h₂ X))
  τ₃ := ModuleCat.ofHom ((K.K₃ X).mapQ (K'.K₃ X) (α.app X).τ₃.hom (h₃ X))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₁ X).mkQ_surjective q
    exact congrArg Submodule.Quotient.mk (congrArg (fun f => f x) (α.app X).comm₁₂)
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₂ X).mkQ_surjective q
    exact congrArg Submodule.Quotient.mk (congrArg (fun f => f x) (α.app X).comm₂₃)

/-- **Actual original coefficient components form a kernel-sequence natural transformation.**
For α,K,K',hᵢ, the restricted coefficient components commute with every
original source map u:X→Y. Apply original α.naturality(u) to each original
submodule element; subtype extensionality gives the three component equalities.
No expected coefficient naturality result is included in K or K'.

Source: derived here.
-/
def compatibleKernelCoefficientNatTrans : K.kernelRowFunctor ⟶ K'.kernelRowFunctor where
  app := compatibleKernelCoefficientApp K K' α h₁ h₂ h₃
  naturality X Y u := by
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f => f x) (congrArg (fun f => f.τ₁) (α.naturality u))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f => f x) (congrArg (fun f => f.τ₂) (α.naturality u))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f => f x) (congrArg (fun f => f.τ₃) (α.naturality u))

/-- **Actual original coefficient components form a quotient-sequence natural transformation.**
For α,K,K',hᵢ, the native quotient component maps commute with every
original u:X→Y. Original α.naturality and quotient representatives prove
naturality of the same actual mapQ maps, with no assumed quotient functor model.

Source: derived here.
-/
def compatibleQuotientCoefficientNatTrans :
    K.quotientRowFunctor ⟶ K'.quotientRowFunctor where
  app := compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃
  naturality X Y u := by
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := (K.K₁ X).mkQ_surjective q
      exact congrArg Submodule.Quotient.mk
        (congrArg (fun f => f x) (congrArg (fun f => f.τ₁) (α.naturality u)))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := (K.K₂ X).mkQ_surjective q
      exact congrArg Submodule.Quotient.mk
        (congrArg (fun f => f x) (congrArg (fun f => f.τ₂) (α.naturality u)))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := (K.K₃ X).mkQ_surjective q
      exact congrArg Submodule.Quotient.mk
        (congrArg (fun f => f x) (congrArg (fun f => f.τ₃) (α.naturality u)))

end CategoryTheory.ShortComplex
