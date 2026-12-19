/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.TrivializationBasic
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Words
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Composition
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Cancellation
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Trivialization
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Reduction
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Normalization
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.ReductionPaths
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.TensorReduction
import MathlibExtTest.CategoryTheory.Bicategory.CoherentLoopReductionIntegrity

/-!
# Public whole-map consumers of coherent loop reduction

These tests use an arbitrary bicategory and its given adjoint equivalence.
The supplied letter trivializations are explicit in the tests that use them.
The comparisons retain both chosen caps, their original structural maps,
the positions of cancellations, and the full tensor and inverse routes.
-/

noncomputable section

namespace CategoryTheory.Bicategory.CoherentLoop.CompleteImportIntegrity

open CategoryTheory Category Bicategory
open IdentityLoop.UnitNormalization Reduction

universe w v u l

variable {B : Type u} [Bicategory.{w, v} B] {a : B} {L : Type l}

example {f g h : a ⟶ a} (P : f ≅ 𝟙 a) (Q : g ≅ 𝟙 a) (R : h ≅ 𝟙 a) :
    compositeTrivialization (compositeTrivialization P Q) R =
      α_ f g h ≪≫ compositeTrivialization P (compositeTrivialization Q R) :=
  compositeTrivialization_assoc P Q R

example (f : L → (a ⟶ a)) (X : FreeMonoidalCategory L)
    {Y Z : FreeMonoidalCategory L} (η : Y ⟶ Z) :
    (wordFunctor f).map (MonoidalCategory.whiskerLeft X η) =
      (wordFunctor f).obj X ◁ (wordFunctor f).map η :=
  wordFunctor_map_whiskerLeft f X η

example (f : L → (a ⟶ a)) (xs ys zs : List L) :
    whiskerRightIso (wordComposition f xs ys) (wordValue f zs) ≪≫
        wordComposition f (xs ++ ys) zs ≪≫ wordAssociationTransport f xs ys zs =
      α_ (wordValue f xs) (wordValue f ys) (wordValue f zs) ≪≫
        whiskerLeftIso (wordValue f xs) (wordComposition f ys zs) ≪≫
          wordComposition f xs (ys ++ zs) :=
  wordComposition_associativity f xs ys zs

example (f : L → (a ⟶ a)) (xs : List L) :
    wordComposition f [] xs = λ_ (wordValue f xs) :=
  wordComposition_left_unit f xs

example (f : L → (a ⟶ a)) (xs : List L) :
    wordComposition f xs [] ≪≫ wordRightUnitTransport f xs = ρ_ (wordValue f xs) :=
  wordComposition_right_unit f xs

example (e : a ≌ a) :
    whiskerRightIso e.unit.symm e.hom ≪≫ λ_ e.hom =
      α_ e.hom e.inv e.hom ≪≫ whiskerLeftIso e.hom e.counit ≪≫ ρ_ e.hom :=
  positive_overlap e

example (e : a ≌ a) :
    whiskerRightIso e.counit e.inv ≪≫ λ_ e.inv =
      α_ e.inv e.hom e.inv ≪≫ whiskerLeftIso e.inv e.unit.symm ≪≫ ρ_ e.inv :=
  negative_overlap e

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) :
    compositeTrivialization T (inverseTrivialization e T) = e.unit.symm :=
  inverseTrivialization_forward_cap e T

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) :
    compositeTrivialization (inverseTrivialization e T) T = e.counit :=
  inverseTrivialization_inverse_cap e T

example (f : L → (a ⟶ a)) (T : (x : L) → f x ≅ 𝟙 a) (xs ys : List L) :
    wordComposition f xs ys ≪≫ wordTrivialization T (xs ++ ys) =
      compositeTrivialization (wordTrivialization T xs) (wordTrivialization T ys) :=
  wordTrivialization_composition T xs ys

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (xs ys : List Bool) :
    wordComposition (signedLetter e) xs ys ≪≫ signedWordTrivialization e T (xs ++ ys) =
      compositeTrivialization (signedWordTrivialization e T xs)
        (signedWordTrivialization e T ys) :=
  signedWordTrivialization_composition e T xs ys

example (xs : List Bool) :
    reduceWord xs = integerWord (wordInteger xs) :=
  reduceWord_eq_integerWord xs

example {f g h h' : a ⟶ a} (C : f ≫ g ≅ 𝟙 a) (η : h ⟶ h') :
    f ◁ g ◁ η ≫ (cancelTail C h').hom = (cancelTail C h).hom ≫ η :=
  cancelTail_naturality C η

example (e : a ≌ a) (xs : List Bool) :
    cancelStepIso e (CancelStep.head true xs) =
      (α_ e.hom e.inv (loopWordValue e xs)).symm ≪≫
        whiskerRightIso e.unit.symm (loopWordValue e xs) ≪≫ λ_ (loopWordValue e xs) := rfl

example (e : a ≌ a) (xs : List Bool) :
    cancelStepIso e (CancelStep.head false xs) =
      (α_ e.inv e.hom (loopWordValue e xs)).symm ≪≫
        whiskerRightIso e.counit (loopWordValue e xs) ≪≫ λ_ (loopWordValue e xs) := rfl

example (e : a ≌ a) {xs ys : List Bool} (t : CancelStep xs ys) :
    normalizeWord e xs ≪≫ eqToIso (congrArg (loopWordValue e) t.reduceWord_eq) =
      cancelStepIso e t ≪≫ normalizeWord e ys :=
  normalizeWord_step e t

example (e : a ≌ a) (xs : List Bool) :
    cancelPathIso e (CancelPath.normalizePath xs) = normalizeWord e xs :=
  cancelPathIso_normalizePath e xs

example (e : a ≌ a) {xs ys : List Bool} (p q : CancelPath xs ys) :
    cancelPathIso e p = cancelPathIso e q :=
  cancelPathIso_unique e p q

example (e : a ≌ a) {xs ys : List Bool} (p q : CancelPath xs ys) :
    (cancelPathIso e p).inv = (cancelPathIso e q).inv :=
  congrArg Iso.inv (cancelPathIso_unique e p q)

example (e : a ≌ a) {xs ys zs : List Bool}
    (h : reduceWord xs = reduceWord ys) (k : reduceWord ys = reduceWord zs) :
    reducedWordComparison e h ≪≫ reducedWordComparison e k =
      reducedWordComparison e (h.trans k) :=
  reducedWordComparison_trans e h k

example (e : a ≌ a) {xs xs' ys ys' : List Bool}
    (p : CancelPath xs xs') (q : CancelPath ys ys') :
    wordComposition (signedLetter e) xs ys ≪≫ cancelPathIso e (p.appendPair q) =
      whiskerRightIso (cancelPathIso e p) (loopWordValue e ys) ≪≫
        whiskerLeftIso (loopWordValue e xs') (cancelPathIso e q) ≪≫
          wordComposition (signedLetter e) xs' ys' :=
  cancelPathIso_appendPair e p q

example (e : a ≌ a) (xs ys : List Bool) :
    wordComposition (signedLetter e) xs ys ≪≫ normalizeWord e (xs ++ ys) ≪≫
        eqToIso (congrArg (loopWordValue e) (reduceWord_append_reduceWord xs ys).symm) =
      whiskerRightIso (normalizeWord e xs) (loopWordValue e ys) ≪≫
        whiskerLeftIso (loopWordValue e (reduceWord xs)) (normalizeWord e ys) ≪≫
          wordComposition (signedLetter e) (reduceWord xs) (reduceWord ys) ≪≫
            normalizeWord e (reduceWord xs ++ reduceWord ys) :=
  normalizeWord_append e xs ys

end CategoryTheory.Bicategory.CoherentLoop.CompleteImportIntegrity

end
