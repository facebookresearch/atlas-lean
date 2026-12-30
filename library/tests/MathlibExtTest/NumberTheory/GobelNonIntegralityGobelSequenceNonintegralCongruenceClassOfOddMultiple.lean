/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GobelNonIntegralityGobelSequenceNonintegralCongruenceClassOfOddMultiple

/-!
# Tests for the non-integral Göbel congruence class
-/

namespace MathlibExtTest.NumberTheory
namespace GobelNonIntegralityGobelSequenceNonintegralCongruenceClassOfOddMultiple

open MetaMathlibExt

example : ∃ l, Even l ∧ 2 ≤ l ∧ l ≤ 14 ∧
    padicValRat 17 (gobelSequence 24 l 17) < 0 ∧
    padicValRat 17 (gobelSequence 24 (l + 17) 17) < 0 ∧
    ∃ n, 1 ≤ n ∧ n ≤ 17 ∧ ¬∃ z : ℤ, gobelSequence 24 (l + 17) n = z := by
  obtain ⟨l, hlEven, hl2, hl14, hclass⟩ :=
    gobelSequence_nonintegral_congruence_class_of_odd_multiple 24 17
      (by decide) (by decide) (by decide) ⟨3, by decide, ⟨1, rfl⟩, rfl⟩
  exact ⟨l, hlEven, hl2, hl14, (hclass l (by omega) rfl).1,
    hclass (l + 17) (by omega) (by omega)⟩

end GobelNonIntegralityGobelSequenceNonintegralCongruenceClassOfOddMultiple
end MathlibExtTest.NumberTheory
