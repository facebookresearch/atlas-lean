/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.InherentAmbiguity

/-!
# Tests for the inherently ambiguous language
-/

open Cslib.Language Cslib.InherentAmbiguityWanted

example : IsInherentlyAmbiguous inherentlyAmbiguousLang :=
  ⟨inherentlyAmbiguousLang_isContextFree, inherently_ambiguous_example⟩

example : ∃ g : ContextFreeGrammar (Fin 3),
    [0, 0, 1, 1, 2] ∈ g.language ∧ [0, 1, 1, 2, 2] ∈ g.language ∧
    ∃ w rs₁ rs₂, rs₁ ≠ rs₂ ∧ LeftDerivation g [Symbol.nonterminal g.initial] w rs₁ ∧
      LeftDerivation g [Symbol.nonterminal g.initial] w rs₂ := by
  obtain ⟨g, hg⟩ := inherentlyAmbiguousLang_isContextFree
  refine ⟨g, ?_, ?_, inherently_ambiguous_example g hg⟩
  · rw [hg]
    exact ⟨2, 2, 1, Or.inl rfl, rfl⟩
  · rw [hg]
    exact ⟨1, 2, 2, Or.inr rfl, rfl⟩
