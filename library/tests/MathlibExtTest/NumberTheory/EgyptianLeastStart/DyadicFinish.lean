/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.DyadicFinish
import Mathlib.Tactic.NormNum

/-!
# The last binary position and a nonintegral dyadic remainder
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example : ∃ s : Finset ℕ, (∀ n ∈ s, 0 < n ∧ n ∣ 8 ∧ ∃ j : ℕ, n = 2 ^ j) ∧
    ∑ n ∈ s, 8 / n = 15 :=
  binary_divisors (b := 3) (by decide) (by decide)

example : ∃ s : Finset ℕ, (∀ n ∈ s, 3 < n ∧ n ≤ 16 ∧ ∃ j : ℕ, n = 2 ^ j) ∧
    ∑ n ∈ s, (1 : ℚ) / n = 5 / 16 :=
  dyadic_finish (b := 4) (by decide) (by norm_num) (by norm_num) ⟨5, by norm_num⟩
