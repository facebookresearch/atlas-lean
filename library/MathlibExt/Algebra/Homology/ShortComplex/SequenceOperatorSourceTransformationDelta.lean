/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SequenceOperatorFamilySourceReindexing

/-!
# Actual source-family transformations and their earned native connecting squares

For an actual source transformation η:F→G, the existing compatible
source transformations on A's simultaneous kernels use the actual original
arrows η(X). Original row exactness, a surjective first operator selector and
actual final-kernel lifting earn both reindexed quotient SES values. Their
native singleδ square uses these actual maps; no quotient isomorphism or
expected source-coordinate boundary is supplied as a result premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.SequenceOperatorFamilies

universe uC vC uD vD uR v uJ uK uH t

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {R : Type uR} [Ring R] {L : C ⥤ ShortComplex (ModuleCat.{v} R)}
  {J : Type uJ} {K : Type uK} {H : Type uH}
  (A : SequenceOperatorFamilies L (J := J) (K := K) (H := H))
  {F G : D ⥤ C} (η : F ⟶ G)

variable (hL : ∀ X, (L.obj X).ShortExact) (hr : Function.Surjective A.r)
  (hl : ∀ X (x₃ : (L.obj X).X₃), x₃ ∈ (⨅ h, (A.c X h).ker) →
    ∃ x₂ : (L.obj X).X₂, x₂ ∈ (⨅ k, (A.b X k).ker) ∧ (L.obj X).g x₂ = x₃)

include hL hr hl

/-- **Actual selector and final-kernel lifting earn each reindexed quotient SES value.**
For X∈D, original hL(FX), selector A.r surjectivity and actual final
kernel lifting at F(X) give the original operator quotient SES. Source
pullback only evaluates these structural data; it assumes no desired short
exactness of a target-model sequence.

Source: derived here.
-/
theorem sourceFamilyQuotient_shortExact (X : D) :
    ((A.compatibleKernels.reindex F).quotientRowFunctor.obj X).ShortExact :=
  A.quotientRowFunctor_shortExact hL hr hl (F.obj X)

section NativeDelta

variable [HasDerivedCategory.{t} (ModuleCat.{v} R)]

/-- **The earned source-family quotient transformation has its native positive boundary square.**
For η:F→G, original row exactness and the actual selector/lifting data
earn SES values at F(X),G(X). Native single-triangle naturality on the
actual compatible sourceQuotientNatTrans(η)(X) gives the original first/third
δ square with shift +1, without expected coordinate or quotient-model outcomes.

Source: derived here.
-/
theorem sourceFamilyQuotient_singleDelta (X : D) :
    (A.sourceFamilyQuotient_shortExact (F := F) hL hr hl X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          ((A.compatibleKernels.sourceQuotientNatTrans η).app X).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          ((A.compatibleKernels.sourceQuotientNatTrans η).app X).τ₃ ≫
        (A.sourceFamilyQuotient_shortExact (F := G) hL hr hl X).singleδ :=
  ((A.sourceFamilyQuotient_shortExact (F := F) hL hr hl X).singleTriangle.map
    (A.sourceFamilyQuotient_shortExact (F := G) hL hr hl X)
    ((A.compatibleKernels.sourceQuotientNatTrans η).app X)).comm₃.symm

end NativeDelta

end CategoryTheory.ShortComplex.SequenceOperatorFamilies
