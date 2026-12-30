/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.ZeroDiagonalInvertibleCount
import Mathlib.Algebra.Field.ZMod

namespace Matrix

private noncomputable abbrev hollow (K : Type*) [Field K] (n : ℕ) :=
  Nat.card {A : Matrix (Fin n) (Fin n) K // IsUnit A ∧ ∀ i, A i i = 0}

private def rhs (q : ℤ) (n : ℕ) : ℤ :=
  q ^ ((n - 1).choose 2) * (q - 1) ^ n * ∑ i ∈ Finset.range (n + 1),
    (-1) ^ i * (n.choose i : ℤ) * ∏ j ∈ Finset.range (n - i), ∑ l ∈ Finset.range (j + 1), q ^ l

private theorem tiny (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    (p : ℤ) * (hollow (ZMod p) n : ℤ) = rhs p n := by
  have h := natCard_isUnit_zeroDiagonal (ZMod p) n hn
  change (Nat.card (ZMod p) : ℤ) * (hollow (ZMod p) n : ℤ) = rhs (Nat.card (ZMod p)) n at h
  simpa only [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] using h

-- In ternary dimension two, both off-diagonal entries must be nonzero.
example : hollow (ZMod 3) 1 = 0 ∧ hollow (ZMod 3) 2 = 4 := by
  have h₁ := tiny 3 1 (by decide)
  have h₂ := tiny 3 2 (by decide)
  change 3 * (hollow (ZMod 3) 1 : ℤ) = rhs 3 1 at h₁
  change 3 * (hollow (ZMod 3) 2 : ℤ) = rhs 3 2 at h₂
  rw [show rhs 3 1 = 0 by decide] at h₁
  rw [show rhs 3 2 = 12 by decide] at h₂
  omega

example : hollow (ZMod 2) 3 = 14 ∧ hollow (ZMod 2) 4 = 984 := by
  have h₃ := tiny 2 3 (by decide)
  have h₄ := tiny 2 4 (by decide)
  change 2 * (hollow (ZMod 2) 3 : ℤ) = rhs 2 3 at h₃
  change 2 * (hollow (ZMod 2) 4 : ℤ) = rhs 2 4 at h₄
  rw [show rhs 2 3 = 28 by decide] at h₃
  rw [show rhs 2 4 = 1968 by decide] at h₄
  omega

-- For a binary 3×3 hollow matrix, the determinant is the sum of the two 3-cycle products.
example : (Finset.univ.filter fun x : Fin 6 → ZMod 2 =>
    x 0 * x 1 * x 2 + x 3 * x 4 * x 5 ≠ 0).card = 14 := by decide

end Matrix
