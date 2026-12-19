/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceCoefficientNaturality

/-!
# Actual original coefficient transformations commute with native connecting maps

When the original L(X),L'(X) are genuine short exact and the structural K,K'
preimage/image conditions earn their quotient SES values, the actual coefficient
components give native single-triangle maps. Their intrinsic δ square retains
original quotient endpoints and shift +1. Actual source maps commute with these
coefficient maps by the earned natural transformation, without an expected δ
or quotient isomorphism premise.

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

/-- **Actual coefficient maps give the native original quotient connecting-map square.**
For original X and α,K,K' with the three actual containments, the earned
quotientRowFunctor(X) and quotientRowFunctor'(X) are genuine SES. Their native
δ maps commute with the actual first and third quotient coefficient maps,
retaining the original quotient objects and positive shift +1.

Source: derived here.
-/
theorem compatibleQuotientCoefficient_singleDelta (X : C) :
    (K.quotientRowFunctor_shortExact hL hp hi X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ X).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ X).τ₃ ≫
        (K'.quotientRowFunctor_shortExact hL' hp' hi' X).singleδ :=
  ((K.quotientRowFunctor_shortExact hL hp hi X).singleTriangle.map
    (K'.quotientRowFunctor_shortExact hL' hp' hi' X)
    (compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ X)).comm₃.symm

/-- **Actual coefficient maps give the native original kernel connecting-map square.**
For original X and the same structural data, the earned kernelRowFunctor
values are genuine SES. The actual restricted coefficient first/third maps
intertwine their native δ maps with the original submodule objects and shift +1;
no expected kernel naturality or connecting-map field is assumed.

Source: derived here.
-/
theorem compatibleKernelCoefficient_singleDelta (X : C) :
    (K.kernelRowFunctor_shortExact hL hp hi X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ X).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ X).τ₃ ≫
        (K'.kernelRowFunctor_shortExact hL' hp' hi' X).singleδ :=
  ((K.kernelRowFunctor_shortExact hL hp hi X).singleTriangle.map
    (K'.kernelRowFunctor_shortExact hL' hp' hi' X)
    (compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ X)).comm₃.symm

/-- **Actual source and quotient coefficient maps commute before applying native δ.**
For u:X→Y, the original quotient functor map then coefficient α(Y) equals
coefficient α(X) then the target quotient functor map. This is the earned
actual coefficient natural transformation square, with both original routes retained.
It removes repeated source/coefficient transport proofs for native connecting-map clients.

Source: derived here.
-/
theorem compatibleQuotientCoefficient_source_interchange {X Y : C} (u : X ⟶ Y) :
    K.quotientRowFunctor.map u ≫ compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ Y =
      compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ X ≫ K'.quotientRowFunctor.map u :=
  (compatibleQuotientCoefficientNatTrans K K' α h₁ h₂ h₃).naturality u

/-- **Actual source and kernel coefficient maps commute in the original restricted rows.**
For u:X→Y, the original kernel functor map then the actual coefficient map
at Y equals the coefficient map at X then the target kernel functor map.
Their original source/coefficient transformation hypotheses are the same actual ones,
with no expected δ square or coefficient functor isomorphism assumed.

Source: derived here.
-/
theorem compatibleKernelCoefficient_source_interchange {X Y : C} (u : X ⟶ Y) :
    K.kernelRowFunctor.map u ≫ compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ Y =
      compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ X ≫ K'.kernelRowFunctor.map u :=
  (compatibleKernelCoefficientNatTrans K K' α h₁ h₂ h₃).naturality u

end CategoryTheory.ShortComplex
