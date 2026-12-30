/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaynardSieve.Weights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Maynard's sieve weights with a fixed modulus
-/

namespace MathlibExtTest.NumberTheory.MaynardSieve.Weights

open MathlibExt.NumberTheory.MaynardSieve WantedExt.NumberTheory.MaynardTaoSieveWeights

-- `(5, 7)` is a sieve tuple for `W = 6`. A common factor with `W` or a repeated prime excludes a
-- tuple.
example : IsSieveTuple 6 ![5, 7] := by decide +kernel

example : ¬ IsSieveTuple 6 ![5, 2] := by decide +kernel

example : ¬ IsSieveTuple 6 ![5, 5] := by decide +kernel

-- A prime may divide `dᵢ` and `eᵢ` for the same `i`, but not `dᵢ` and `eⱼ` for `i ≠ j`.
example : CrossCoprime ![5, 7] ![5, 1] := by decide

example : ¬ CrossCoprime ![5, 7] ![1, 5] := by decide

/-- For `R = 1` the only tuple of divisors is `(1, …, 1)`, so every weight is `F(0)²`. -/
example (F : (Fin 2 → ℝ) → ℝ) (n : ℕ) : sieveWeight 1 0 ![0, 2] F 1 n = F 0 ^ 2 := by
  simp [sieveWeight, lamCoeff, yCoeff, tupleBox, IsSieveTuple, Nat.modEq_one, Pi.zero_def]

private theorem tupleBox_one_two : tupleBox 1 2 = {![1], ![2]} := by decide

private theorem lamCoeff_one : lamCoeff 1 (fun _ : Fin 1 → ℝ => 1) 2 ![1] = 2 := by
  norm_num [lamCoeff, yCoeff, IsSieveTuple, tupleBox_one_two, Nat.prime_two.squarefree]

private theorem lamCoeff_two : lamCoeff 1 (fun _ : Fin 1 → ℝ => 1) 2 ![2] = -2 := by
  norm_num [lamCoeff, yCoeff, IsSieveTuple, tupleBox_one_two, Nat.prime_two.squarefree,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]

/-- One shift, `W = 1`, `R = 2` and the constant profile `1`: here `λ₁ = 2` and `λ₂ = -2`, so the
weight is `4` at odd numbers and `0` at even numbers. -/
example : sieveWeight 1 0 ![0] (fun _ => 1) 2 3 = 4 := by
  norm_num [sieveWeight, Nat.modEq_one, tupleBox_one_two, lamCoeff_one, lamCoeff_two]

example : sieveWeight 1 0 ![0] (fun _ => 1) 2 4 = 0 := by
  norm_num [sieveWeight, Nat.modEq_one, tupleBox_one_two, lamCoeff_one, lamCoeff_two]

/-- Off the residue class of `v₀` the weights vanish. -/
example (F : (Fin 1 → ℝ) → ℝ) (R : ℝ) : sieveWeight 6 1 ![0] F R 2 = 0 := by
  have h : ¬ 2 ≡ 1 [MOD 6] := by decide
  simp [sieveWeight, h]

/-- The weights of `maynardTaoWeightPair` are non-negative, by those with a fixed modulus. -/
example (k : ℕ) (h : Fin k → ℕ) (N v₀ : ℕ) (R : ℝ) (F : (Fin k → ℝ) → ℝ) (n : ℕ) :
    0 ≤ (maynardTaoWeightPair k h N v₀ R F).2 n := by
  rw [maynardTaoWeightPair_eq]
  exact sieveWeight_nonneg _ _ _ _ _ _

end MathlibExtTest.NumberTheory.MaynardSieve.Weights
