/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreadditiveCoefficientRetractSequenceComposition

/-!
# Actual source pullback commutes with coefficient-functor retract descent

For original L:I→ShortComplex C and an actual natural retract E→F→E,
descend coherent F-splitting maps and then pull back along U:J→I, or
first pull back the F-data and descend. Both constructions use the same
actual original coefficient and splitting maps at U(X), with only native
source-functor parentheses differing. The equalities reduce source/coefficient
transport boilerplate without a desired splitting or kernel comparison premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uI vI uJ vJ uC vC uD vD

variable {I : Type uI} [Category.{vI} I] {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (L : I ⥤ ShortComplex C) (E F : C ⥤ D) [E.Additive] [F.Additive]
  (i : E ⟶ F) (r : F ⟶ E) (hir : i ≫ r = 𝟙 E)
  (σ : PreadditiveSequenceNaturalSplitting (L ⋙ F.mapShortComplex)) (U : J ⥤ I)

/-- **Actual source pullback commutes with the descended original retraction map.**
For X∈J, descend σ through i,r and evaluate at U(X). Alternatively,
pull back σ and descend through the same original coefficient maps. Both
retractions are i₂;σ.r(U(X));r₁, on the unchanged original E sequence
objects; no expected source-coordinate or splitting equality is assumed.

Source: derived here.
-/
theorem coefficientRetractSequence_reindex_r (X : J) :
    ((coefficientRetractSequenceSplitting L E F i r hir σ).reindex U).r X =
      (coefficientRetractSequenceSplitting (U ⋙ L) E F i r hir (σ.reindex U)).r X := rfl

/-- **Actual source pullback commutes with the descended original section map.**
For X, both source/coefficient orders use i₃;σ.s(U(X));r₂. The actual
original source functor and coefficient transformations therefore yield the
same E-section, without an additional target exactness or kernel-model
isomorphism premise.

Source: derived here.
-/
theorem coefficientRetractSequence_reindex_s (X : J) :
    ((coefficientRetractSequenceSplitting L E F i r hir σ).reindex U).s X =
      (coefficientRetractSequenceSplitting (U ⋙ L) E F i r hir (σ.reindex U)).s X := rfl

/-- **The native descended splitting retains source/coefficient exchange on original objects.**
For X, native Splitting constructed after source pullback equals the one
descended from original σ(U(X)). They use the same original retraction,
section and actual equations, so this is native original-map coherence and
not an assumed source splitting model or comparison factory.

Source: derived here.
-/
theorem coefficientRetractSequence_reindex_splitting (X : J) :
    ((coefficientRetractSequenceSplitting L E F i r hir σ).reindex U).splitting X =
      (coefficientRetractSequenceSplitting (U ⋙ L) E F i r hir (σ.reindex U)).splitting X := rfl

end CategoryTheory.ShortComplex
