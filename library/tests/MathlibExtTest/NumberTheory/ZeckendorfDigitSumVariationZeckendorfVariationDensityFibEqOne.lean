/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityFibEqOne

/-!
# Tests for Fibonacci shifts of the Zeckendorf digit sum
-/

open MetaMathlibExt

variable (μ : ℤ → ℝ) (hμ : ∀ d : ℤ, Set.HasDensity
  {n : ℕ | ((Nat.zeckendorf (n + 1)).length : ℤ) - (Nat.zeckendorf n).length = d} (μ d))

include hμ in
example : Set.HasDensity
    {n : ℕ | ((Nat.zeckendorf (n + 5)).length : ℤ) - (Nat.zeckendorf n).length = -2}
    (μ (-2)) :=
  zeckendorf_variation_density_fib_eq_one (ℓ := 5) (by decide) μ hμ (-2)

include hμ in
example (d : ℤ) : ∃ a : ℝ,
    Set.HasDensity
      {n : ℕ | ((Nat.zeckendorf (n + 2)).length : ℤ) - (Nat.zeckendorf n).length = d} a ∧
    Set.HasDensity
      {n : ℕ | ((Nat.zeckendorf (n + 8)).length : ℤ) - (Nat.zeckendorf n).length = d} a :=
  ⟨μ d, zeckendorf_variation_density_fib_eq_one (ℓ := 3) (by decide) μ hμ d,
    zeckendorf_variation_density_fib_eq_one (ℓ := 6) (by decide) μ hμ d⟩
