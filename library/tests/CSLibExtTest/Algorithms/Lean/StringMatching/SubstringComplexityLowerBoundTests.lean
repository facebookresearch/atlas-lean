/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.StringMatching.SubstringComplexityLowerBound

/-! # Tests for the space lower bound in terms of substring complexity -/

namespace Cslib.CombinatoricsOnWords.LowerBoundTests

-- Powers of a letter have complexity one; the empty string and strings with two letters do not.
example : (substringComplexity ([7, 7, 7] : List ℕ)).val = 1 :=
  (substringComplexity_eq_one_iff _).mpr ⟨7, 3, by decide, rfl⟩

example : (substringComplexity ([] : List ℕ)).val ≠ 1 := by
  rw [ne_eq, substringComplexity_eq_one_iff]
  rintro ⟨a, m, hm, h⟩
  exact absurd (congrArg List.length h) (by simp; omega)

example : (substringComplexity ([7, 8] : List ℕ)).val ≠ 1 := by
  rw [ne_eq, substringComplexity_eq_one_iff]
  rintro ⟨a, m, -, h⟩
  obtain ⟨-, h⟩ := List.eq_replicate_iff.mp h
  exact absurd ((h 7 (by simp)).trans (h 8 (by simp)).symm) (by decide)

-- Codes over two symbols: some string of complexity `δ` needs that many bits.
example : ∃ c : ℝ, 0 < c ∧ ∀ n δ : ℕ, 2 ≤ δ → δ ≤ n → ∀ encode : List (Fin n) → List Bool,
    Function.Injective encode → ∃ T : List (Fin n), T.length = n ∧
      (substringComplexity T).val = δ ∧
        c * (δ * max 1 (Real.logb 2 (n / δ)) * Real.logb 2 n) ≤ (encode T).length := by
  obtain ⟨c, hc, h⟩ := exists_long_encoding_of_substringComplexity
  refine ⟨c, hc, fun n δ hδ hδn encode inj ↦ ?_⟩
  simpa using h n δ hδ hδn Bool 1 le_rfl (by simp) encode inj.injOn

-- Codes in words of `w` bits.
example : ∃ c : ℝ, 0 < c ∧ ∀ n δ w : ℕ, 2 ≤ δ → δ ≤ n → 1 ≤ w →
    ∀ encode : List (Fin n) → List (Fin (2 ^ w)), Function.Injective encode →
      ∃ T : List (Fin n), T.length = n ∧ (substringComplexity T).val = δ ∧
        c * (δ * max 1 (Real.logb 2 (n / δ)) * Real.logb 2 n) ≤ w * (encode T).length := by
  obtain ⟨c, hc, h⟩ := exists_long_encoding_of_substringComplexity
  exact ⟨c, hc, fun n δ w hδ hδn hw encode inj ↦
    h n δ hδ hδn (Fin (2 ^ w)) w hw (by simp) encode inj.injOn⟩

end Cslib.CombinatoricsOnWords.LowerBoundTests
