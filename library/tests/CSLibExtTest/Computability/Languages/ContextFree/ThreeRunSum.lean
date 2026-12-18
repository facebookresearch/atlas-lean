/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.ThreeRunSum

/-! # Ternary and binary instances of the additive-run grammar -/

open Cslib.Language

namespace CSLibExtTest.ThreeRunSum

private abbrev ternary := threeRunSumGrammar (0 : Fin 3) 1 2
private abbrev binary := threeRunSumGrammar false true false

example : [] ∈ ternary.language := by
  rw [threeRunSumGrammar_language]
  exact ⟨0, 0, rfl⟩

example : [1, 1, 2, 2] ∈ ternary.language ∧ [0, 2] ∈ ternary.language := by
  rw [threeRunSumGrammar_language]
  exact ⟨⟨0, 2, rfl⟩, ⟨1, 0, rfl⟩⟩

example : [0, 0, 1, 2, 2, 2] ∈ ternary.language := by
  rw [threeRunSumGrammar_language]
  exact ⟨2, 1, rfl⟩

-- Both leading runs have the right order, but the final block is one letter short.
example : [0, 0, 1, 2, 2] ∉ ternary.language := by
  rw [threeRunSumGrammar_language]
  rintro ⟨i, j, h⟩
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hlen
  omega

-- With no middle ones, the first and last zero blocks coalesce into an even-length word.
example (n : ℕ) : List.replicate (n + n) false ∈ binary.language := by
  rw [threeRunSumGrammar_language]
  exact ⟨n, 0, by simp only [Nat.add_zero, List.replicate_zero, List.append_nil, List.replicate_add]⟩

example : [false, false, true, false, false, false] ∈ binary.language := by
  rw [threeRunSumGrammar_language]
  exact ⟨2, 1, rfl⟩

example : ¬ IsAmbiguous ternary := threeRunSumGrammar_not_isAmbiguous (by decide) (by decide)
example : ¬ IsAmbiguous binary := threeRunSumGrammar_not_isAmbiguous (by decide) (by decide)

example : ¬ binary.language.IsRegular := by
  rw [threeRunSumGrammar_language]
  exact binaryThreeRunSum_classification.2

end CSLibExtTest.ThreeRunSum
