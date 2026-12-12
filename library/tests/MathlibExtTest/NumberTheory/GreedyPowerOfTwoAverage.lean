/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GreedyPowerOfTwoAverage
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.OeisConjecturesWanted

example : IsLeast {x : ℕ | 0 < x ∧ x ≠ 1 ∧ ∃ ℓ : ℕ, 1 + x = 2 * 2 ^ ℓ} 3 := by
  refine ⟨⟨by decide, by decide, 1, by decide⟩, ?_⟩
  intro x hx
  obtain ⟨_, hd, ℓ, hs⟩ := hx
  cases ℓ with
  | zero => norm_num at hs; omega
  | succ ℓ =>
    rw [pow_succ] at hs
    have hp : 0 < (2 : ℕ) ^ ℓ := pow_pos (by decide) _
    omega

example (a : ℕ → ℕ) (h1 : a 1 = 1)
    (hgreedy : ∀ n, 2 ≤ n →
      IsLeast {x : ℕ | 0 < x ∧ (∀ i ∈ Finset.Icc 1 (n - 1), a i ≠ x) ∧
        ∃ ℓ : ℕ, (∑ i ∈ Finset.Icc 1 (n - 1), a i) + x = n * 2 ^ ℓ} (a n)) :
    a 4 = 10 ∧ a 5 = 4 := by
  constructor
  · have he : Even (4 : ℕ) := ⟨2, by decide⟩
    simpa [he] using greedy_powTwo_average a h1 hgreedy 4 (by decide)
  · have ho : ¬ Even (5 : ℕ) := by rintro ⟨k, hk⟩; omega
    simpa [ho] using greedy_powTwo_average a h1 hgreedy 5 (by decide)
