/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfRealExpansion

/-!
# Tests for real Zeckendorf expansions

The binary list gives the usual powers of `1/2`. The list `[2, 0, 8]` tests an interior
zero followed by a larger digit, so the upper bound on a digit depends on the prefix.
-/

open MetaMathlibExt

example : Set.BijOn (fun x : ℕ → ℕ => ∑' i, (x i : ℝ) * (1 / 2 : ℝ) ^ (i + 1))
    (lStarCollection [1, 1]) (Set.Ioo 0 1) := by
  obtain ⟨⟨Q, ⟨ha, hp, hb⟩, _⟩, hall⟩ :=
    existsUnique_lStar_fundamentalSequence [1, 1] (by decide) (by decide)
  have heq := (hall Q ha hp hb).2.2 (1 / 2) (by norm_num) (by
    norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
  rwa [funext heq] at hb

example {Q R : ℕ → ℝ} (ha : StrictAnti Q) (hp : ∀ i, 0 < Q i ∧ Q i < 1)
    (hb : Set.BijOn (fun x : ℕ → ℕ => ∑' i, (x i : ℝ) * Q i) (lStarCollection [2, 0, 8])
      (Set.Ioo 0 1)) (ha' : StrictAnti R) (hp' : ∀ i, 0 < R i ∧ R i < 1)
    (hb' : Set.BijOn (fun x : ℕ → ℕ => ∑' i, (x i : ℝ) * R i) (lStarCollection [2, 0, 8])
      (Set.Ioo 0 1)) : Q = R :=
  (existsUnique_lStar_fundamentalSequence [2, 0, 8] (by decide) (by decide)).1.unique
    ⟨ha, hp, hb⟩ ⟨ha', hp', hb'⟩

example : (∀ x ∈ lStarCollection [2, 0, 8], ∀ y ∈ lStarCollection [2, 0, 8],
    DescLexLT x y ↔ ∑' i, (x i : ℝ) * (1 / 3 : ℝ) ^ (i + 1) <
      ∑' i, (y i : ℝ) * (1 / 3 : ℝ) ^ (i + 1)) ∧
    ∑' i, (maxLStarBlock [2, 0, 8] 1 i : ℝ) * (1 / 3 : ℝ) ^ (i + 1) = 1 / 3 := by
  obtain ⟨⟨Q, ⟨ha, hp, hb⟩, _⟩, hall⟩ :=
    existsUnique_lStar_fundamentalSequence [2, 0, 8] (by decide) (by decide)
  obtain ⟨hlex, hmax, hpow⟩ := hall Q ha hp hb
  have heq := hpow (1 / 3) (by norm_num) (by
    norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
  rw [funext heq] at hlex hmax
  exact ⟨hlex, by simpa using (hmax 0).symm⟩

example : (List.range 5).map (blockStartAfter [2, 0, 8] (fun i => [2, 0, 7, 0].getD i 0)) =
    [0, 0, 0, 3, 4] := by decide
