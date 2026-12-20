/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive and left-exact restriction of sheaves

The pushforward along a continuous site functor is precomposition of the
underlying presheaf. Its forgetful comparison is the identity isomorphism.
Faithfulness and reflection of limits therefore give additivity and preservation
of limits of every shape supported by the coefficient category.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC vC uD vD uA vA uI vI

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [HasSheafify J A] [HasSheafify K A]
  (f : C ⥤ D) [Functor.IsContinuous.{vA} f J K]

/-- Continuous restriction is additive on arbitrary abelian coefficient sheaves. -/
instance sheafPushforwardContinuous_additive : (f.sheafPushforwardContinuous A J K).Additive := by
  letI : (f.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A).Additive := by
    change (sheafToPresheaf K A ⋙ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj f.op).Additive
    infer_instance
  exact Functor.additive_of_comp_faithful _ (sheafToPresheaf J A)

/-- Restriction preserves any limit shape available in the coefficient category. -/
lemma sheafPushforwardContinuous_preservesLimitsOfShape
    (I : Type uI) [Category.{vI} I] [HasLimitsOfShape I A] :
    PreservesLimitsOfShape I (f.sheafPushforwardContinuous A J K) := by
  letI : PreservesLimitsOfShape I
      (f.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A) :=
    preservesLimitsOfShape_of_natIso
      (f.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J A)

/-- Continuous restriction is left exact without a flatness or cohomology hypothesis. -/
instance sheafPushforwardContinuous_preservesFiniteLimits :
    PreservesFiniteLimits (f.sheafPushforwardContinuous A J K) where
  preservesFiniteLimits I := sheafPushforwardContinuous_preservesLimitsOfShape J K A f I

end CategoryTheory.Functor
