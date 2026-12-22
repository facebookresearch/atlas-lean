/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.BinaryCountRatio

/-!
# Tests for the two-to-one binary languages

Extract ordinary grammar witnesses at multiplier two. Test the empty word, an interleaved word
at equality, and a word on each side of the boundary against the same pair of grammars.
-/

namespace Cslib.Language

private theorem ratioTwoWitnesses : ∃ g h : ContextFreeGrammar Bool, ∀ w : List Bool,
    (w ∈ g.language ↔ w.count false = 2 * w.count true) ∧
    (w ∈ h.language ↔ w.count false ≠ 2 * w.count true) := by
  obtain ⟨g, hg⟩ := isContextFree_count_false_eq_mul_count_true 2
  obtain ⟨h, hh⟩ := isContextFree_count_false_ne_mul_count_true 2
  exact ⟨g, h, fun w => by rw [hg, hh]; exact ⟨Iff.rfl, Iff.rfl⟩⟩

example : ∃ g h : ContextFreeGrammar Bool,
    [] ∈ g.language ∧ [] ∉ h.language ∧
    [false, true, false] ∈ g.language ∧ [false, true, false] ∉ h.language ∧
    [true, false] ∉ g.language ∧ [true, false] ∈ h.language ∧
    [false, true, false, false] ∉ g.language ∧ [false, true, false, false] ∈ h.language := by
  obtain ⟨g, h, hw⟩ := ratioTwoWitnesses
  refine ⟨g, h, ?_⟩
  simp only [fun w => (hw w).1, fun w => (hw w).2]
  decide

end Cslib.Language
