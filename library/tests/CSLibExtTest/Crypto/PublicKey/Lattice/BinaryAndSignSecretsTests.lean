/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.Lattice.BinaryAndSignSecrets
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret.Tests

open Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret
open Cslib.Probability.PMF (uniformOfFintype)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open scoped Matrix

/-- A sample modulo `5` with two rows and two columns: `A = (1 2; 3 4)` and `b = (0, 1)`. -/
private def sample₀ : BinarySignSample 5 2 2 := (!![1, 2; 3, 4], ![0, 1])

private theorem inv_two_five : (2 : ZMod 5)⁻¹ = 3 :=
  ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)

-- Halving modulo `5` multiplies by `3`: `A` becomes `(3 1; 4 2)`, whose row sums `4` and `1` are
-- subtracted from `b`.
private theorem binaryToSign_sample₀ : binaryToSign sample₀ = (!![3, 1; 4, 2], ![1, 0]) := by
  rw [binaryToSign, inv_two_five]
  decide

-- Doubling: `A` becomes `(2 4; 1 3)`, and the row sums `3` and `7` of `A` are added to `b`.
example : signToBinary sample₀ = (!![2, 4; 1, 3], ![3, 3]) := by
  decide

-- The two maps undo each other on this sample.
example : signToBinary (binaryToSign sample₀) = sample₀ ∧
    binaryToSign (signToBinary sample₀) = sample₀ := by
  simp only [binaryToSign, signToBinary, inv_two_five]
  decide

-- The data of a sample are its modulus, dimension and sample count, then the least nonnegative
-- representatives of `A`, row by row, and of `b`.
private theorem binarySignSampleData_sample₀ :
    binarySignSampleData sample₀ = (5, 2, 2, [[1, 2], [3, 4]], [0, 1]) := by
  decide

-- The polynomial-time algorithm of `binaryAndSignSecretsEquivalent` halves the data of the
-- sample modulo `5`.
example : ∃ f : ℕ × ℕ × ℕ × List (List ℕ) × List ℕ → ℕ × ℕ × ℕ × List (List ℕ) × List ℕ,
    IsPolyTime f ∧ f (5, 2, 2, [[1, 2], [3, 4]], [0, 1]) = (5, 2, 2, [[3, 1], [4, 2]], [1, 0]) := by
  obtain ⟨f, g, hf, -, hfg⟩ := (binaryAndSignSecretsEquivalent (q := 5) (n := 2) (m := 2)
    (by norm_num) ⟨2, rfl⟩ (by norm_num) (by norm_num) (PMF.pure 0)).2.2.2.2.2.2.2.2.2.2
  refine ⟨f, hf, ?_⟩
  have h := (hfg 5 2 2 (by norm_num) ⟨2, rfl⟩ (by norm_num) (by norm_num) sample₀).1
  rw [binarySignSampleData_sample₀, binaryToSign_sample₀] at h
  rw [h]
  decide

-- `binaryAndSignSecretsEquivalent_of_odd` needs neither `3 ≤ q` nor positive dimensions: here
-- the modulus is `1` and the samples have no rows and no columns.
example (χ : PMF (ZMod 1)) :
    (uniformOfFintype (BinarySignSample 1 0 0)).map binaryToSign =
      uniformOfFintype (BinarySignSample 1 0 0) :=
  (binaryAndSignSecretsEquivalent_of_odd (q := 1) (n := 0) (m := 0) odd_one χ).2.2.2.2.2.2.1

/-- A sample modulo `5` in dimension zero, with two rows and no columns, and `b = (3, 4)`. -/
private def sample₁ : BinarySignSample 5 0 2 := (0, ![3, 4])

-- The algorithms of `binaryAndSignSecretsEquivalent_of_odd` are also correct in dimension zero,
-- which the wanted theorem excludes: halving keeps the right-hand side of `sample₁`.
example : ∃ f : ℕ × ℕ × ℕ × List (List ℕ) × List ℕ → ℕ × ℕ × ℕ × List (List ℕ) × List ℕ,
    IsPolyTime f ∧ f (5, 0, 2, [[], []], [3, 4]) = (5, 0, 2, [[], []], [3, 4]) := by
  obtain ⟨f, g, hf, -, hfg⟩ := (binaryAndSignSecretsEquivalent_of_odd (q := 5) (n := 0) (m := 2)
    ⟨2, rfl⟩ (PMF.pure 0)).2.2.2.2.2.2.2.2.2.2
  refine ⟨f, hf, ?_⟩
  have hdata : binarySignSampleData sample₁ = (5, 0, 2, [[], []], [3, 4]) := by
    decide
  have hout : binarySignSampleData (binaryToSign sample₁) = (5, 0, 2, [[], []], [3, 4]) := by
    rw [binaryToSign, inv_two_five]
    decide
  have h := (hfg 5 0 2 ⟨2, rfl⟩ sample₁).1
  rw [hdata, hout] at h
  exact h

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret.Tests
