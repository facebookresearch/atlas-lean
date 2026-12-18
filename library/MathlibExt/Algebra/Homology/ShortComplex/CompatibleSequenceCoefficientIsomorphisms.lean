/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceCoefficientComposition

/-!
# Actual identity and isomorphism transport of compatible kernel/quotient functors

The identity original coefficient transformation induces the identity native
kernel and quotient functor maps. An actual natural isomorphism e:L≅L' whose
forward and inverse components preserve the original submodules yields natural
isomorphisms of their compatible kernel and quotient functors. These two-sided
containments are structural, not assumed quotient or kernel isomorphism outcomes.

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

/-- **The actual original identity coefficient map induces the identity quotient functor map.**
For original L,K, each identity component preserves Kᵢ(X), and native mapQ
sends [x] to [x]. These actual identity row maps form the identity natural
transformation of K.quotientRowFunctor, with no expected model or identity premise.

Source: derived here.
-/
theorem compatibleQuotientCoefficientNatTrans_id :
    compatibleQuotientCoefficientNatTrans K K (𝟙 L)
      (fun X x hx => hx) (fun X x hx => hx) (fun X x hx => hx) =
      𝟙 K.quotientRowFunctor := by
  apply NatTrans.ext
  funext X
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₁ X).mkQ_surjective q
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₂ X).mkQ_surjective q
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₃ X).mkQ_surjective q
    rfl

/-- **The actual original identity coefficient map induces the identity kernel functor map.**
For L,K, the identity original coefficient component restricts to identity
on each original Kᵢ(X). Native subtype extensionality gives the identity
transformation of K.kernelRowFunctor, with no assumed kernel transport outcome.

Source: derived here.
-/
theorem compatibleKernelCoefficientNatTrans_id :
    compatibleKernelCoefficientNatTrans K K (𝟙 L)
      (fun X x hx => hx) (fun X x hx => hx) (fun X x hx => hx) =
      𝟙 K.kernelRowFunctor := by
  apply NatTrans.ext
  funext X
  apply ShortComplex.hom_ext
  all_goals
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

variable (e : L ≅ L')
  (h₁ : ∀ X, K.K₁ X ≤ (K'.K₁ X).comap (e.hom.app X).τ₁.hom)
  (h₂ : ∀ X, K.K₂ X ≤ (K'.K₂ X).comap (e.hom.app X).τ₂.hom)
  (h₃ : ∀ X, K.K₃ X ≤ (K'.K₃ X).comap (e.hom.app X).τ₃.hom)
  (g₁ : ∀ X, K'.K₁ X ≤ (K.K₁ X).comap (e.inv.app X).τ₁.hom)
  (g₂ : ∀ X, K'.K₂ X ≤ (K.K₂ X).comap (e.inv.app X).τ₂.hom)
  (g₃ : ∀ X, K'.K₃ X ≤ (K.K₃ X).comap (e.inv.app X).τ₃.hom)

/-- **An actual original natural isomorphism gives the native quotient functor isomorphism.**
For e:L≅L' and actual two-sided submodule containments hᵢ,gᵢ, use native
compatible quotient coefficient maps for e.hom and e.inv. Their composites
are identities on original representatives because e's actual components are inverse.
No quotient NatIso or expected kernel model is supplied as a premise.

Source: derived here.
-/
def compatibleQuotientCoefficientNatIso : K.quotientRowFunctor ≅ K'.quotientRowFunctor where
  hom := compatibleQuotientCoefficientNatTrans K K' e.hom h₁ h₂ h₃
  inv := compatibleQuotientCoefficientNatTrans K' K e.inv g₁ g₂ g₃
  hom_inv_id := by
    apply NatTrans.ext
    funext X
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := (K.K₁ X).mkQ_surjective q
      exact congrArg Submodule.Quotient.mk
        (congrArg (fun f => f x) (congrArg (fun f => f.τ₁) (e.hom_inv_id_app X)))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := (K.K₂ X).mkQ_surjective q
      exact congrArg Submodule.Quotient.mk
        (congrArg (fun f => f x) (congrArg (fun f => f.τ₂) (e.hom_inv_id_app X)))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := (K.K₃ X).mkQ_surjective q
      exact congrArg Submodule.Quotient.mk
        (congrArg (fun f => f x) (congrArg (fun f => f.τ₃) (e.hom_inv_id_app X)))
  inv_hom_id := by
    apply NatTrans.ext
    funext X
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := (K'.K₁ X).mkQ_surjective q
      exact congrArg Submodule.Quotient.mk
        (congrArg (fun f => f x) (congrArg (fun f => f.τ₁) (e.inv_hom_id_app X)))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := (K'.K₂ X).mkQ_surjective q
      exact congrArg Submodule.Quotient.mk
        (congrArg (fun f => f x) (congrArg (fun f => f.τ₂) (e.inv_hom_id_app X)))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := (K'.K₃ X).mkQ_surjective q
      exact congrArg Submodule.Quotient.mk
        (congrArg (fun f => f x) (congrArg (fun f => f.τ₃) (e.inv_hom_id_app X)))

/-- **An actual original natural isomorphism gives the native kernel functor isomorphism.**
For the same e and two-sided containments, native restrictions of e.hom and
e.inv are actual inverse maps on every original Kᵢ(X). The resulting native
NatIso keeps original submodule carriers and assumes no kernel transport conclusion.

Source: derived here.
-/
def compatibleKernelCoefficientNatIso : K.kernelRowFunctor ≅ K'.kernelRowFunctor where
  hom := compatibleKernelCoefficientNatTrans K K' e.hom h₁ h₂ h₃
  inv := compatibleKernelCoefficientNatTrans K' K e.inv g₁ g₂ g₃
  hom_inv_id := by
    apply NatTrans.ext
    funext X
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f => f x) (congrArg (fun f => f.τ₁) (e.hom_inv_id_app X))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f => f x) (congrArg (fun f => f.τ₂) (e.hom_inv_id_app X))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f => f x) (congrArg (fun f => f.τ₃) (e.hom_inv_id_app X))
  inv_hom_id := by
    apply NatTrans.ext
    funext X
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f => f x) (congrArg (fun f => f.τ₁) (e.inv_hom_id_app X))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f => f x) (congrArg (fun f => f.τ₂) (e.inv_hom_id_app X))
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f => f x) (congrArg (fun f => f.τ₃) (e.inv_hom_id_app X))

end CategoryTheory.ShortComplex
