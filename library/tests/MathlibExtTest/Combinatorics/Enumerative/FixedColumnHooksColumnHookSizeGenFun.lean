/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FixedColumnHooksColumnHookSizeGenFun
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Hooks of prescribed length in a fixed column: a concrete count

In the first column of the partitions of two, only the bottom square of `(1, 1)` has hook
length one. Both generating functions reduce to a single summand, and the shifted form starts
at degree `m + k - 1 = 1`.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 4 (`integers-2025-A28-thm-4`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksColumnHookSizeGenFun

open PowerSeries MathlibExt MetaMathlibExt

private noncomputable def denom : ℚ⟦X⟧ := ∏ i ∈ Finset.range 3, (1 - X ^ (1 + i))

private theorem coeff_one_denom_inv : coeff 1 denom⁻¹ = 1 := by
  have hc : constantCoeff denom = 1 := by
    simp [denom, Finset.prod_range_succ]
  have hl : coeff 1 denom = -1 := by
    have e : denom = 1 - X - X ^ 2 + X ^ 4 + X ^ 5 - X ^ 6 := by
      simp only [denom, Finset.prod_range_succ, Finset.prod_range_zero]
      ring
    rw [e]
    simp [coeff_X_pow, coeff_one, coeff_X]
  have h := congrArg (coeff 1) (PowerSeries.mul_inv_cancel denom (by simp [hc]))
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ] at h
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply,
    hc, hl, constantCoeff_inv, coeff_one] at h
  norm_num at h
  linarith

private theorem count_two :
    ((∑ p : (2 : ℕ).Partition, ((Finset.Icc 1 2).filter (fun s =>
      1 ≤ partitionRowLen p s ∧ partitionHookLength p s 1 = (1 : ℕ))).card : ℕ) : ℚ) =
      coeff 2 (denom⁻¹ * X) := by
  rw [(columnHook_size_genFun 2 1 1 le_rfl le_rfl).1]
  simp [denom]

-- The first identity at `n = 2`, `m = 1`, `k = 1` counts one square.
example : ((∑ p : (2 : ℕ).Partition, ((Finset.Icc 1 2).filter (fun s =>
    1 ≤ partitionRowLen p s ∧ partitionHookLength p s 1 = (1 : ℕ))).card : ℕ) : ℚ) = 1 := by
  rw [count_two, coeff_succ_mul_X, coeff_one_denom_inv]

-- The shifted identity gives the same count.
example : ((∑ p : (2 : ℕ).Partition, ((Finset.Icc 1 2).filter (fun s =>
    1 ≤ partitionRowLen p s ∧ partitionHookLength p s 1 = (1 : ℕ))).card : ℕ) : ℚ) =
      coeff 1 denom⁻¹ := by
  rw [(columnHook_size_genFun 2 1 1 le_rfl le_rfl).2]
  simp [denom, coeff_succ_X_mul]

end MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksColumnHookSizeGenFun
