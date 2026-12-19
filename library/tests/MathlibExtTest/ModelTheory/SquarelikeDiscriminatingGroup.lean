/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.SquarelikeDiscriminatingGroup
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# Applying the squarelike group theorem

Integer-valued functions on binary words can store two independent functions by prefixing
their arguments with different letters. Thus this infinite group discriminates its square.
-/

open FirstOrder.Language
open MathlibExt.ModelTheory.SquarelikeDiscriminatingGroupKourovka15Problem86Wanted

private abbrev WordGroup := List Bool → Multiplicative ℤ

private def store (x : WordGroup × WordGroup) : WordGroup
  | [] => 1
  | false :: w => x.1 w
  | true :: w => x.2 w

private theorem wordDiscriminating : IsDiscriminating WordGroup := by
  let f : WordGroup × WordGroup →* WordGroup := MonoidHom.mk' store (by
    intro a b
    funext w
    cases w with
    | nil => simp [store]
    | cons c w => cases c <;> rfl)
  intro S hS
  refine ⟨f, fun x hx he => hS x hx (Prod.ext ?_ ?_)⟩
  · exact funext fun w => congrFun he (false :: w)
  · exact funext fun w => congrFun he (true :: w)

example : ∃ (D : Type) (_ : Group D), IsDiscriminating D ∧
    (letI := groupLanguageStructure WordGroup; letI := groupLanguageStructure D;
      groupLanguage.ElementarilyEquivalent WordGroup D) :=
  squarelikeElementarilyEquivalentToDiscriminating_holds WordGroup
    ⟨WordGroup, inferInstance, wordDiscriminating, fun _ _ => Iff.rfl⟩
