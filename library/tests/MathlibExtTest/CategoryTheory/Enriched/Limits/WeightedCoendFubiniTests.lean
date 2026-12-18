/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Enriched.Limits.WeightedCoendFubini

/-!
# Coupled weighted-coend product clients

The weight and diagram are arbitrary enriched functors on the tensor-product
source. The clients retain both coordinate Hom objects, both generator maps,
and an independent enriching category. No ordinary structure on either index
or symmetry of the enriching category is inferred.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory Enriched Limits
open scoped MonoidalClosed

universe uV vV uA uB

namespace WeightedCoendFubiniClients

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
  [BraidedCategory V] [MonoidalClosed V]
  {A : Type uA} [EnrichedCategory V A]
  {B : Type uB} [EnrichedCategory V B]
  (W : EnrichedFunctor V (A × B)ᵒᵖ V) (F : EnrichedFunctor V (A × B) V)

example (a a' : A) (b b' : B) :
    (weightedCoend.Fubini.stepA a a' b ⊗ₘ weightedCoend.Fubini.stepB a' b b') ≫
        eComp V (a, b) (a', b) (a', b') =
      𝟙 ((a ⟶[V] a') ⊗ (b ⟶[V] b')) :=
  weightedCoend.Fubini.stepA_comp_stepB a a' b b'

example (a a' : A) (b b' : B) :
    (weightedCoend.Fubini.stepB a b b' ⊗ₘ weightedCoend.Fubini.stepA a a' b') ≫
        eComp V (a, b) (a, b') (a', b') =
      (β_ (b ⟶[V] b') (a ⟶[V] a')).hom :=
  weightedCoend.Fubini.stepB_comp_stepA a a' b b'

example {X : V} (q : ∀ p, weightedCoend.objects W F p ⟶ X) :
    (∀ p p', weightedCoend.face0 W F p p' ≫ q p =
      weightedCoend.face1 W F p p' ≫ q p') ↔
        weightedCoend.Fubini.AxisBalanced W F q :=
  weightedCoend.Fubini.balanced_iff_axes W F q

variable [HasCoproduct (weightedCoend.objects W F)]
  [HasCoproduct (weightedCoend.relations W F)]
  [HasCoequalizer (weightedCoend.leftMap W F) (weightedCoend.rightMap W F)]
  [HasCoproduct (weightedCoend.Fubini.simultaneousRelations W F)]
  [HasCoequalizer (weightedCoend.Fubini.simultaneousLeft W F)
    (weightedCoend.Fubini.simultaneousRight W F)]

example : weightedCoend.Fubini.simultaneous W F ≅ weightedCoend W F :=
  weightedCoend.Fubini.productIso W F

example (p : A × B) :
    weightedCoend.Fubini.generator W F p ≫ (weightedCoend.Fubini.productIso W F).hom =
      weightedCoend.ι W F p :=
  weightedCoend.Fubini.productIso_hom_generator W F p

example (p : A × B) :
    weightedCoend.ι W F p ≫ (weightedCoend.Fubini.productIso W F).inv =
      weightedCoend.Fubini.generator W F p :=
  weightedCoend.Fubini.productIso_inv_generator W F p

example : True := by
  fail_if_success exact (inferInstance : Category A)
  fail_if_success exact (inferInstance : Category B)
  fail_if_success exact (inferInstance : MonoidalCategory A)
  fail_if_success exact (inferInstance : MonoidalCategory B)
  fail_if_success exact (inferInstance : SymmetricCategory V)
  fail_if_success exact (inferInstance : IsSeparator (𝟙_ V))
  trivial

end WeightedCoendFubiniClients
