/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.PrimeFractionalParts

open MathlibExt.NumberTheory.SquarefreeBinomial

open Filter

example :
    ∀ᶠ R : ℕ in atTop, ∀ v : ℕ, (R ^ 64) ^ 4 ≤ v → v ≤ (R ^ 64) ^ 70 →
      ((primeBlock (R ^ 64)).card : ℝ) ≤ ∑ p ∈ primeBlock (R ^ 64), cutSum p v := by
  filter_upwards [cutSum_bounds] with R hR
  intro v hv hv'
  exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 147 / 100))
    (hR v hv hv').1
