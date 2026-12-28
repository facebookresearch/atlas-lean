/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.HintikkaLemma

/-!
# Tests for Hintikka's lemma

A Hintikka set is satisfiable, so it cannot contain both a formula and its negation.
-/

open Cslib.Logic.PL.Tableau

namespace CSLibExtTest.Logics.Propositional.HintikkaLemmaTests

example {Atom : Type*} {H : Set (Formula Atom)} (hH : IsHintikkaSet H) (F : Formula Atom)
    (hF : F ∈ H) : Formula.neg F ∉ H := by
  intro hnF
  obtain ⟨v, hv⟩ := hH.satisfiable
  have h1 := hv F hF
  have h2 := hv _ hnF
  simp [h1] at h2

end CSLibExtTest.Logics.Propositional.HintikkaLemmaTests
