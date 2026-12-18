/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.PolyaVinogradov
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
