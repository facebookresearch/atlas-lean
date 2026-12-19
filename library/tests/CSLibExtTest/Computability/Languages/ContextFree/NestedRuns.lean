/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.NestedRuns

/-! # Boundary cases and a mixed derivation for nested runs -/

open Cslib.Language

namespace CSLibExtTest.NestedRuns

example : [] ∈ nestedRunGrammar.language := by
  rw [nestedRunGrammar_language]
  exact ⟨0, 0, rfl⟩

example : [true, true, false, false] ∈ nestedRunGrammar.language := by
  rw [nestedRunGrammar_language]
  exact ⟨0, 2, rfl⟩

example : [false, false, true, true] ∈ nestedRunGrammar.language := by
  rw [nestedRunGrammar_language]
  exact ⟨2, 0, rfl⟩

example : [false, false, true, false, true, true] ∈ nestedRunGrammar.language := by
  rw [nestedRunGrammar_language]
  exact ⟨2, 1, rfl⟩

-- Equal numbers of zeros and ones do not suffice: 001101 has mismatched outside runs.
example : [false, false, true, true, false, true] ∉ nestedRunGrammar.language := by
  rw [nestedRunGrammar_language]
  rintro ⟨i, j, h⟩
  have hlen := congrArg List.length h
  simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate] at hlen
  have hp : (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) := by omega
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction

example : nestedRunGrammar.language.IsContextFree ∧ ¬nestedRunGrammar.language.IsRegular := by
  rw [nestedRunGrammar_language]
  exact ⟨nestedRunLanguage_isContextFree, nestedRunLanguage_not_isRegular⟩

end CSLibExtTest.NestedRuns
