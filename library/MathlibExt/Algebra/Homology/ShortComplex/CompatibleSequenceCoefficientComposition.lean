/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceCoefficientNaturality

/-!
# Actual vertical composition of kernel/quotient coefficient transformations

Original coefficient transformations α:L→L',β:L'→L'' compose their actual
submodule containments. The native restricted and quotient coefficient maps
respect this composition and identity, on original subtype or quotient
representatives. The resulting natural transformations keep original row
objects and no quotient model, expected naturality or connecting-map field.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uR v

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  {L L' L'' : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (K : CompatibleSequenceSubmodules L) (K' : CompatibleSequenceSubmodules L')
  (K'' : CompatibleSequenceSubmodules L'') (α : L ⟶ L') (β : L' ⟶ L'')
  (h₁ : ∀ X, K.K₁ X ≤ (K'.K₁ X).comap (α.app X).τ₁.hom)
  (h₂ : ∀ X, K.K₂ X ≤ (K'.K₂ X).comap (α.app X).τ₂.hom)
  (h₃ : ∀ X, K.K₃ X ≤ (K'.K₃ X).comap (α.app X).τ₃.hom)
  (g₁ : ∀ X, K'.K₁ X ≤ (K''.K₁ X).comap (β.app X).τ₁.hom)
  (g₂ : ∀ X, K'.K₂ X ≤ (K''.K₂ X).comap (β.app X).τ₂.hom)
  (g₃ : ∀ X, K'.K₃ X ≤ (K''.K₃ X).comap (β.app X).τ₃.hom)

/-- **Original quotient coefficient components respect actual vertical composition.**
For X, native mapQ of (α;β)ᵢ with the composed actual containment equals
mapQ(αᵢ);mapQ(βᵢ) in all three original quotient endpoints. Original
representatives prove the row map equality, preserving the same quotient relations.

Source: derived here.
-/
theorem compatibleQuotientCoefficientApp_comp (X : C) :
    compatibleQuotientCoefficientApp K K'' (α ≫ β)
      (fun X x hx => g₁ X (h₁ X hx))
      (fun X x hx => g₂ X (h₂ X hx))
      (fun X x hx => g₃ X (h₃ X hx)) X =
      compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ X ≫
        compatibleQuotientCoefficientApp K' K'' β g₁ g₂ g₃ X := by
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

/-- **Original kernel coefficient components respect actual vertical composition.**
For X, native restriction of (α;β)ᵢ equals the actual composite of the two
restricted maps. Every underlying value is βᵢ(αᵢ(x)), so subtype extensionality
earns the same row equality without new kernel-model or exactness assumptions.

Source: derived here.
-/
theorem compatibleKernelCoefficientApp_comp (X : C) :
    compatibleKernelCoefficientApp K K'' (α ≫ β)
      (fun X x hx => g₁ X (h₁ X hx))
      (fun X x hx => g₂ X (h₂ X hx))
      (fun X x hx => g₃ X (h₃ X hx)) X =
      compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ X ≫
        compatibleKernelCoefficientApp K' K'' β g₁ g₂ g₃ X := by
  apply ShortComplex.hom_ext
  all_goals
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

/-- **Actual quotient coefficient natural transformations compose vertically.**
The components of the native compatible quotient transformation for α;β are
exactly the actual composites above. NatTrans extensionality gives equality
with the two earned natural transformations composed, without expected functor transport.

Source: derived here.
-/
theorem compatibleQuotientCoefficientNatTrans_comp :
    compatibleQuotientCoefficientNatTrans K K'' (α ≫ β)
      (fun X x hx => g₁ X (h₁ X hx))
      (fun X x hx => g₂ X (h₂ X hx))
      (fun X x hx => g₃ X (h₃ X hx)) =
      compatibleQuotientCoefficientNatTrans K K' α h₁ h₂ h₃ ≫
        compatibleQuotientCoefficientNatTrans K' K'' β g₁ g₂ g₃ := by
  apply NatTrans.ext
  funext X
  exact compatibleQuotientCoefficientApp_comp K K' K'' α β h₁ h₂ h₃ g₁ g₂ g₃ X

/-- **Actual kernel coefficient natural transformations compose vertically.**
For α,β and the same structural actual containments, kernel restriction
components compose exactly. Their earned natural transformations therefore
respect vertical composition on the original compatible kernel functors.

Source: derived here.
-/
theorem compatibleKernelCoefficientNatTrans_comp :
    compatibleKernelCoefficientNatTrans K K'' (α ≫ β)
      (fun X x hx => g₁ X (h₁ X hx))
      (fun X x hx => g₂ X (h₂ X hx))
      (fun X x hx => g₃ X (h₃ X hx)) =
      compatibleKernelCoefficientNatTrans K K' α h₁ h₂ h₃ ≫
        compatibleKernelCoefficientNatTrans K' K'' β g₁ g₂ g₃ := by
  apply NatTrans.ext
  funext X
  exact compatibleKernelCoefficientApp_comp K K' K'' α β h₁ h₂ h₃ g₁ g₂ g₃ X

end CategoryTheory.ShortComplex
