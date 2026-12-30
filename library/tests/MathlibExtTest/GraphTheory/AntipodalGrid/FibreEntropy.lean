/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.AntipodalGrid.FibreEntropy
import Mathlib.Algebra.BigOperators.Fin

open MathlibExt.GraphTheory.AntipodalGrid

-- Unequal totals with one empty fibre in each histogram.
example : (1 : ℝ) ≤ 3 + 12 * 2 ^ 2 * (Real.log (2 * 2 / 2) + Real.log (2 * 1 / 1)) := by
  let a : Fin 2 → ℕ := fun i => if i = 0 then 2 else 0
  let b : Fin 2 → ℕ := fun j => if j = 1 then 1 else 0
  obtain ⟨i, j, hi, hj, h⟩ := quantile_pair (by decide : 0 < 2) a b
    (A := 2) (B := 1) (by simp [a]) (by simp [b])
    (by decide) (by decide)
  have h₁ : i = 0 := by by_contra hn; simp [a, hn] at hi
  have h₂ : j = 1 := by by_contra hn; simp [b, hn] at hj
  subst i j
  simpa [a, b] using h
