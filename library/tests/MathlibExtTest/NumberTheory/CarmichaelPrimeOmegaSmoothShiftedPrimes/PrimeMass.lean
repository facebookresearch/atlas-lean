/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.PrimeMass
import Mathlib.Tactic

open Real Finset Filter MetaMathlibExt.SmoothShiftedPrimes
open scoped ArithmeticFunction.vonMangoldt

-- Check the strict lower and weak upper endpoints with two admissible powers.
example : ∀ᶠ X : ℝ in atTop, ∃ S : Finset ℕ,
    (∀ p ∈ S, Nat.Prime p ∧ X ^ (9 / 20 : ℝ) < p ∧ (p : ℝ) ≤ X ^ (47 / 100 : ℝ)) ∧
    (47 / 100 - 9 / 20) / 2 * log X ≤ (∑ p ∈ S, log p / p) ∧
    ∀ T : ℝ, 1 ≤ T → T ≤ X →
      |∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (errorWeight S n * weight T n)| ≤ 14 * X :=
  eventually_moduli (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
