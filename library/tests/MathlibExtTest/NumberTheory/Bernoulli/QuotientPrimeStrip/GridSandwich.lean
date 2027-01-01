/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.GridSandwich

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset

example (J : ℕ) (hJ : 0 < (J : ℝ)) (δ : ℝ) (hδ : 0 < δ) :
    |(((range J).filter fun (j : ℕ) => 1 / 2 ≤ j / (J : ℝ)).card : ℝ) - (1 - 1 / 2) * J| ≤
      (2 * δ + 1 / J + (1 / δ) ^ 2 / J) * J := by
  have ht (p : ℕ) (hp : p ∈ range J) : p / (J : ℝ) ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one hJ).mpr (by exact_mod_cast (mem_range.mp hp).le)⟩
  simpa only [card_range, mul_zero, add_zero] using
    (grid_sums J).discrepancy le_rfl ht hJ hδ (c := 1 / 2) (by norm_num [Set.mem_Icc])

example : ((range 4).filter fun j => 2 ≤ j).card = 2 := by decide
