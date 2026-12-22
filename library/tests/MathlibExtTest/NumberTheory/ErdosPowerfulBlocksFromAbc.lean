/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosPowerfulBlocksFromAbc

open MathlibExt.NumberTheory.ErdosPowerfulBlocksFromAbc

-- The threshold selects the whole prime power, including a nonmultiple exponent.
example : Nat.kFullPart 0 0 = 1 := by decide +kernel
example : Nat.kFullPart 1 6 = 6 := by decide +kernel
example : Nat.powerfulPart 24 = 8 := by decide +kernel
example : Nat.kFullPart 3 48 = 16 := by decide +kernel
example : Nat.kFullPart 4 48 = 16 := by decide +kernel
example : Nat.kFullPart 5 48 = 1 := by decide +kernel
example (n : ℕ) : Nat.kFullPart 2 n = Nat.powerfulPart n := rfl

-- In 2, 3, 4 the two copies of the prime 2 in 4 combine with the one in 2.
-- The individual powerful parts give 4, but the product 24 has powerful part 8.
example : ∏ i ∈ Finset.Ico 2 5, Nat.powerfulPart i = 4 := by decide +kernel
example : Nat.powerfulPart (Nat.ascFactorial 2 3) = 8 := by decide +kernel
example : ∏ i ∈ Finset.Ico 2 5, Nat.kFullPart 3 i = 1 := by decide +kernel
example : Nat.kFullPart 3 (Nat.ascFactorial 2 3) = 8 := by decide +kernel

-- The threshold follows the choice of length and exponent slack.
example (habc : MetaMathlibExt.AbcConjecture) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (Nat.powerfulPart (n.ascFactorial (ℓ + 1)) : ℝ) < (n : ℝ) ^ (2 + ε) :=
  Filter.eventually_atTop.mp (erdos_935.variants.parts_i_of_abc habc ε hε ℓ hℓ)
