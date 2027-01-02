/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Untyped.HoweKeyLemma
import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Untyped.OmegaExamples

/-! # Tests for Howe's key lemma under call by value -/

open Cslib.LambdaCalculus.LocallyNameless.Untyped Term CallByValue
open OmegaExamples (I)

-- Even a constant function must evaluate its argument.
example {x a : Term Empty} (h : Eval (.app (.abs I) x) a) : ∃ b, Eval x b := by
  cases h with
  | app _ hx _ => exact ⟨_, hx⟩

-- The identity applied to itself returns the body of the identity.
example {y : Term Empty} (h : AppSimilar (.app I I) y) :
    ∃ b, Eval y b ∧ OpenSimilar 1 (.bvar 0) b := by
  have hi : Eval I (.bvar 0) := .abs rfl
  have he : Eval (.app I I) (.bvar 0) := .app hi hi hi
  obtain ⟨b, hb, hbody⟩ := key_and_similarity.1 _ _ _ he ((key_and_similarity.2.1 _ _).mpr h)
  exact ⟨b, hb, (key_and_similarity.2.2 1 _ _).mp hbody⟩

-- Closing the outer slot under a binder leaves the bound variable untouched.
example {y v : Term Empty} (hv : LcAt 1 v)
    (h : Howe OpenSimilar 1 (.abs (.app (.bvar 0) (.bvar 1))) y) :
    AppSimilar (.abs (.app (.bvar 0) (.abs v))) (openRec 0 (.abs v) y) := by
  have hs := (key_and_similarity.2.2 1 _ _).mp h
  rw [OpenSimilar] at hs
  exact hs.2.2 v hv
