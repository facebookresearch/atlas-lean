/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoMomentCoinCountExtrema
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (x : Fin 3 → ℝ) (h : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ y : Fin 3 → ℝ, (∑ i, y i) = ∑ i, x i ∧ (∑ i, y i ^ 2) = ∑ i, x i ^ 2 ∧
      (∀ i j k, 0 < y i → y i < y j → y j < y k → y k < 1 → False) ∧
      x 0 * x 1 * x 2 ≤ y 0 * y 1 * y 2 := by
  let L : List (Fin 3) := [0, 1, 2]
  have mem : ∀ i, i ∈ L := by intro i; fin_cases i <;> decide
  obtain ⟨_, y, _, hy, _, t, bound⟩ := two_moment_coin_count_extrema L (by decide) mem x h
    (fun k => if k = 3 then 1 else 0)
  refine ⟨y, hy.2.1, hy.2.2, t, ?_⟩
  simpa [L, mul_assoc] using (bound x ⟨h, rfl, rfl⟩).2
