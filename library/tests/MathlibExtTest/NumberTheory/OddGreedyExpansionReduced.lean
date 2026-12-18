/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.OddGreedyExpansionReduced

open MathlibExt.NumberTheory.OddGreedyExpansionWanted

-- The denominators are 3 and 5, with positive remainder after the first step.
example : ∃ x₁ x₂ : ℕ, MetaMathlibExt.IsOddGreedyChoice (8 / 15 : ℚ) x₁ ∧
    MetaMathlibExt.IsOddGreedyChoice ((8 / 15 : ℚ) - 1 / (x₁ : ℚ)) x₂ ∧
      (8 / 15 : ℚ) - 1 / (x₁ : ℚ) - 1 / (x₂ : ℚ) = 0 := by
  have hrem : (8 / 15 : ℚ) - 1 / ((3 : ℕ) : ℚ) = 1 / ((5 : ℕ) : ℚ) := by norm_num
  refine ⟨3, 5, (isOddGreedyChoice_iff 8 15 3 (by decide) (by decide) (by decide)).mpr
    (by decide), ?_, ?_⟩
  · rw [hrem]
    exact (isOddGreedyChoice_iff 1 5 5 (by decide) (by decide) (by decide)).mpr (by decide)
  · rw [hrem, sub_self]

-- The same fraction has the certificate r = 9, t = 0, computed without the new theorem.
example : (0 < (9 : ℕ)) ∧ 9 < 2 * 8 ∧ Nat.Coprime 9 (2 * 8) ∧
    (15 : ℤ) = ((8 * (∏ p ∈ (9 : ℕ).primeFactors, p ^ ((padicValNat p 9 + 1) / 2)) : ℕ) : ℤ) - 9 := by
  have hpf : (9 : ℕ).primeFactors = {3} :=
    Nat.primeFactors_prime_pow (k := 2) (by decide) (by decide : Nat.Prime 3)
  have hv : padicValNat 3 9 = 2 := by
    rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization (by decide : Nat.Prime 3)]
    exact Nat.factorization_pow_self (n := 2) (by decide : Nat.Prime 3)
  refine ⟨by decide, by decide, by decide, ?_⟩
  norm_num [hpf, hv]

-- Use Corollary 5 with a cubed prime: rounding 3/2 up gives x₁ = 9, not 3.
example : ∃ x₁ x₂ : ℕ, MetaMathlibExt.IsOddGreedyChoice (14 / 99 : ℚ) x₁ ∧
    MetaMathlibExt.IsOddGreedyChoice ((14 / 99 : ℚ) - 1 / (x₁ : ℚ)) x₂ ∧
      (14 / 99 : ℚ) - 1 / (x₁ : ℚ) - 1 / (x₂ : ℚ) = 0 := by
  apply (twoTermOddGreedy_reduced_iff 14 99 (by decide)).mpr
  refine ⟨by decide, 27, 0, by decide, by decide, by decide, ?_⟩
  have hpf : (27 : ℕ).primeFactors = {3} :=
    Nat.primeFactors_prime_pow (k := 3) (by decide) (by decide : Nat.Prime 3)
  have hv : padicValNat 3 27 = 3 := by
    rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization (by decide : Nat.Prime 3)]
    exact Nat.factorization_pow_self (n := 3) (by decide : Nat.Prime 3)
  norm_num [hpf, hv]

-- Division by zero gives zero, so the first choice would require 0 < 0.
example : ¬ ∃ x : ℕ, MetaMathlibExt.IsOddGreedyChoice ((1 : ℚ) / 0) x := by
  rintro ⟨x, hx⟩
  simpa using hx.pos_r

-- With zero numerator there is no positive r in the required interval.
example : ¬ ∃ r : ℕ, 0 < r ∧ r < 2 * 0 := by omega
