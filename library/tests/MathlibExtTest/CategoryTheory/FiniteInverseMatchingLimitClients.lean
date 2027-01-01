/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.FiniteInverseMatchingLimit

/-! The complete original finite inverse source retains the actual whole class law derived
from every original matching test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
public section

universe w v u
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.PosetMatchingLimits
open CategoryTheory.Limits.FiniteInverseMatchingLimit

namespace CategoryTheory.Limits.FiniteInverseMatchingLimitClients

/-- The actual whole original finite inverse limit map belongs to the class proved from all
its genuine original relative matching maps. -/
theorem originalFiniteInverseLimitClass {J : Type w} [PartialOrder J] [Finite J]
    {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C] (W : MorphismProperty C)
    [W.ContainsIdentities] [W.RespectsIso] [W.IsStableUnderBaseChange] [W.IsStableUnderComposition]
    {X Y : J ⥤ C} (f : X ⟶ Y) (hm : ∀ p, W (relativeMatchingMap f p)) : W (limMap f) :=
  limitMap_mem W f hm

end CategoryTheory.Limits.FiniteInverseMatchingLimitClients
