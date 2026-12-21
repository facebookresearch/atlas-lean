/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDensityRegularOverpartitionSevenSelfSimilarity
import Mathlib.Tactic.NormNum

/-! # Tests for self-similarity of 7-regular overpartition counts -/

open MetaMathlibExt

-- The first scaling preserves a nonzero residue: the eight overpartitions of 3 give 1 modulo 7.
open Finset Polynomial in
example : Nat.ModEq 7 (regularOverpartitionCount 7 147) 1 := by
  have h : Nat.ModEq 7 (regularOverpartitionCount 7 147) (regularOverpartitionCount 7 3) :=
    regularOverpartition_seven_self_similarity 0 1
  have h₃ : regularOverpartitionCount 7 3 = 8 := by
    rw [← regularOverpartitionCount_eq_coeff_truncatedProduct 7 3 3 (by decide) le_rfl]
    rw [show ((Icc 1 3).filter (fun k : ℕ => ¬7 ∣ k)) = {1, 2, 3} by decide]
    norm_num [Finset.sum_range_succ, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ,
      Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_add]
  rw [h₃] at h
  exact h.trans (by decide)

-- The initial index may itself be divisible by seven; the exponent is unrestricted.
example (k : ℕ) : Nat.ModEq 7 (regularOverpartitionCount 7 (7 ^ (2 * k) * 7))
    (regularOverpartitionCount 7 7) :=
  regularOverpartition_seven_self_similarity 1 k
