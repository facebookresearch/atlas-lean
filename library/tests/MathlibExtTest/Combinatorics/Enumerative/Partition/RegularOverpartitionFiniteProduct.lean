/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularOverpartition
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.NormNum

/-! # Finite generating function tests for regular overpartitions -/

open Finset Polynomial MetaMathlibExt

private noncomputable def truncatedProduct (ℓ N : ℕ) : ℕ[X] :=
  ∏ k ∈ (Icc 1 N).filter (fun k => ¬ ℓ ∣ k),
    (1 + X ^ k) * ∑ i ∈ range (N + 1), X ^ (k * i)

private theorem coeff_mul_range (p q : ℕ[X]) (n : ℕ) :
    (p * q).coeff n = ∑ i ∈ range (n + 1), p.coeff i * q.coeff (n - i) :=
  (Polynomial.coeff_mul p q n).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n)

-- At weight three, the allowed partitions are `3` and `1 + 1 + 1`.
-- Each has two possible markings, and the factor for size two must contribute nothing.
private theorem coeff_three : (truncatedProduct 2 4).coeff 3 = 4 := by
  have h : (Icc 1 4).filter (fun k : ℕ => ¬ 2 ∣ k) = {1, 3} := by decide +kernel
  unfold truncatedProduct
  rw [h, prod_insert (by decide : 1 ∉ ({3} : Finset ℕ)), prod_singleton]
  norm_num [coeff_mul_range, sum_range_succ, Polynomial.finsetSum_coeff, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

example : (truncatedProduct 2 4).coeff 3 = 4 := coeff_three

-- Divisibility by one removes every factor, including when the cutoff is zero.
example : (truncatedProduct 1 0).coeff 0 = 1 := by
  norm_num [truncatedProduct, Polynomial.coeff_one]

example : (truncatedProduct 1 2).coeff 2 = 0 := by
  norm_num [truncatedProduct, Polynomial.coeff_one]

-- A public API client, separate from the coefficient computation.
example : regularOverpartitionCount 2 3 = 4 :=
  (regularOverpartitionCount_eq_coeff_truncatedProduct 2 4 3 (by decide) (by decide)).symm.trans
    coeff_three
