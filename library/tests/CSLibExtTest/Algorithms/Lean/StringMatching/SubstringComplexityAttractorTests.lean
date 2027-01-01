/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.StringMatching.SubstringComplexityAttractor

/-!
Examples of the attractor bound: the empty string, whose empty attractor gives `δ ≤ 0`; every
string, whose set of all positions is an attractor, so that `δ(T) ≤ |T|`; and width one, where an
attractor has at least as many positions as the string has distinct letters.
-/

namespace Cslib.CombinatoricsOnWords.SubstringComplexityAttractorTests

open MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

-- The empty set is a string attractor of the empty string, so its substring complexity is `0`.
example : (substringComplexity ([] : List ℕ)).val ≤ 0 := by
  have h : IsStringAttractor [] ∅ := ⟨by simp, fun i j _ hj ↦ absurd hj (by simp)⟩
  simpa using (substringComplexity_le_card_of_isStringAttractor h).2

-- The set of all positions is a string attractor, so `δ(T)` is at most the length of `T`.
example (T : List ℕ) : (substringComplexity T).val ≤ T.length := by
  have h : IsStringAttractor T (Finset.range T.length) :=
    ⟨fun x hx ↦ Finset.mem_range.1 hx, fun i j hij hj ↦
      ⟨i, j, hij, hj, rfl, i, Finset.mem_range.2 (by omega), le_rfl, hij⟩⟩
  simpa using (substringComplexity_le_card_of_isStringAttractor h).2

-- At width one: a string attractor has at least as many positions as the string has distinct
-- letters.
example {T : List ℕ} {Γ : Finset ℕ} (hΓ : IsStringAttractor T Γ) :
    distinctSubstringCount T 1 ≤ Γ.card := by
  simpa using (substringComplexity_le_card_of_isStringAttractor hΓ).1 1 le_rfl

end Cslib.CombinatoricsOnWords.SubstringComplexityAttractorTests
