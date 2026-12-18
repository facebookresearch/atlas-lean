/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.PolyaVinogradov
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.Vaughan
import MathlibExt.NumberTheory.SiegelWalfisz.Main

open MetaMathlibExt.NumberTheory.PrimeCounting MathlibExt.NumberTheory.SiegelWalfisz

-- The residue-class error vanishes at `y = 0` for the trivial modulus.
example : bombieriVinogradovResidueError 0 1 0 = 0 := by
  simp [bombieriVinogradovResidueError, Chebyshev.psiResidueClass_of_lt_one]

-- The Bombieri–Vinogradov theorem at `A = 1`.
example : ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧
    ∀ x : ℕ, x₀ ≤ x → bombieriVinogradovSum x 1 ≤ C * (x : ℝ) / Real.log (x : ℝ) := by
  simpa using bombieriVinogradov 1 one_pos

-- The prime number theorem with a power-of-logarithm error, at `A = 2`.
example : ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
    |∑ n ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt n - x| ≤
      C * x / Real.log x ^ (2 : ℝ) :=
  MathlibExt.NumberTheory.SiegelWalfisz.primeNumberTheoremLogPowerError 2 two_pos

-- The Siegel–Walfisz bound, at `A = B = 1`.
example : ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (1 : ℝ) → χ ≠ 1 →
      ‖∑ n ∈ Finset.range (⌊x⌋₊ + 1), χ n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        C * x / Real.log x ^ (1 : ℝ) :=
  MathlibExt.NumberTheory.SiegelWalfisz.siegelWalfiszCharacterBound 1 1 one_pos one_pos

-- Pólya–Vinogradov for a primitive character modulo `q ≥ 2`.
example {q : ℕ} (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc 0 N, χ n‖ ≤ Real.sqrt q * (1 + Real.log q) :=
  MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.norm_sum_Ioc_le_of_isPrimitive
    hq χ hχ 0 N

-- Vaughan's Type I coefficient at `W = 2`, `t = 4`: of the divisors `1, 2, 4`, only `b = 2` has
-- `b ≤ 2` and `4 / b ≤ 2`, so the coefficient is `μ(2) Λ(2) = -log 2`.
example : MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.vaughanTypeICoeff 2 4 =
    -Real.log 2 := by
  rw [MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.vaughanTypeICoeff,
    show Nat.divisors 4 = {1, 2, 4} by decide]
  simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]

-- Vaughan's Type II coefficient just above the cut-off: the divisor `2 > 1` of `2` gives `μ(2)`.
example : MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.vaughanTypeIICoeff 1 2 = -1 := by
  rw [MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.vaughanTypeIICoeff,
    Nat.Prime.divisors Nat.prime_two]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two]

-- At the cut-off itself no divisor of `2` exceeds `W = 2`, so the Type II coefficient vanishes.
example : MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.vaughanTypeIICoeff 2 2 = 0 := by
  rw [MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.vaughanTypeIICoeff,
    Nat.Prime.divisors Nat.prime_two]
  simp

-- At `m = 0` the divisor set is empty, so the Type II coefficient is `0` for every cut-off.
example (W : ℕ) :
    MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.vaughanTypeIICoeff W 0 = 0 := by
  simp [MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.vaughanTypeIICoeff]
