/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.ChungLemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for `MathlibExt.Analysis.Series.ChungLemma` -/

namespace MathlibExtTest.ChungLemma

open MetaMathlibExt

-- Test section: the recursion with equality, `c = 2` and `d = 1`, started at `v 0 = 1`. Lean's
-- division by zero gives `v 1 = 1` and `v 2 = 0`, and the lemma gives `v n ≤ 1 / n` from `n₀ = 2`.
/-- The recursion `v (n + 1) = (1 - 2 / n) * v n + 1 / n ^ 2` with `v 0 = 1`. -/
noncomputable def v : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - 2 / n) * v n + 1 / n ^ 2

example : v 2 = 0 := by
  norm_num [v]

example : ∀ n ≥ (2 : ℕ), v n ≤ max ((2 : ℕ) * v 2) (1 / (2 - 1)) / n :=
  le_div_of_chung_recursion (c := 2) (d := 1) (n₀ := 2) (by norm_num) (by norm_num)
    (by norm_num) fun n _ => le_of_eq rfl

-- Test section: with no forcing term the bound is `max (n₀ u n₀) 0 / n`.
example (u : ℕ → ℝ) (hu : ∀ n ≥ 3, u (n + 1) ≤ (1 - 3 / n) * u n + 0 / n ^ 2) :
    ∀ n ≥ 3, u n ≤ max ((3 : ℕ) * u 3) (0 / (3 - 1)) / n :=
  le_div_of_chung_recursion (n₀ := 3) (by norm_num) le_rfl (by norm_num) hu

-- Test section: a sequence that is `0` from `n₀` on stays below `d / ((c - 1) n)`.
example (c d : ℝ) (hc : 1 < c) (hd : 0 ≤ d) (n₀ : ℕ) (hn₀ : c ≤ n₀) :
    ∀ n ≥ n₀, (0 : ℝ) ≤ max ((n₀ : ℝ) * 0) (d / (c - 1)) / n :=
  le_div_of_chung_recursion (u := fun _ => 0) hc hd hn₀ fun n _ => by
    simp only [mul_zero, zero_add]
    positivity

end MathlibExtTest.ChungLemma
