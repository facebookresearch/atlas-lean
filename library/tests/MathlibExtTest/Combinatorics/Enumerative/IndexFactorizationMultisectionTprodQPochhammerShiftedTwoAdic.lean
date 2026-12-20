/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.IndexFactorizationMultisectionTprodQPochhammerShiftedTwoAdic
import Mathlib.Tactic.NormNum

/-!
# Tests for the 2-adic multisection of the infinite q-Pochhammer symbol

* At `a = 1 / 2` and `q = 1 / 2` the theorem applies at a nonzero argument in the open
  unit disk.
* At `a = 0` every shifted symbol is `(0; ·)∞ = 1`, so the product is `1`.
* At `q = 0` both sides evaluate to `1 - a`.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.IndexFactorizationMultisectionTprodQPochhammerShiftedTwoAdic

open MetaMathlibExt.QPochhammer

private theorem norm_half_lt_one : ‖(1 / 2 : ℂ)‖ < 1 := by
  norm_num [norm_div, Complex.norm_ofNat]

private theorem norm_half_dyadic_lt_one (j : ℕ) : ‖(1 / 2 : ℂ) ^ 2 ^ j‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) norm_half_lt_one (by positivity)

private theorem norm_zero_dyadic_lt_one (j : ℕ) : ‖(0 : ℂ) ^ 2 ^ j‖ < 1 := by
  rw [zero_pow (by positivity : 2 ^ j ≠ 0), norm_zero]
  exact zero_lt_one

/-- Exercise the public theorem at a nonzero argument in the open unit disk. -/
example :
    (∏' j : ℕ, (qPochhammerInf ((1 / 2 : ℂ) * (1 / 2) ^ (2 ^ j - 1)) ((1 / 2) ^ 2 ^ (j + 1))
          (norm_half_dyadic_lt_one (j + 1))
        / qPochhammerInf ((1 / 2 : ℂ) * (1 / 2) ^ (2 ^ (j + 1) - 1)) ((1 / 2) ^ 2 ^ (j + 1))
          (norm_half_dyadic_lt_one (j + 1))) ^ 2 ^ j) =
      qPochhammerInf (1 / 2) (1 / 2) norm_half_lt_one :=
  MetaMathlibExt.tprod_qPochhammer_shifted_twoAdic (1 / 2) (1 / 2) norm_half_lt_one

/-- At `a = 0` every shifted symbol is `(0; ·)∞ = 1`, so the multisection product is `1`. -/
example (q : ℂ) (hq : ‖q‖ < 1) :
    (∏' j : ℕ, (qPochhammerInf (0 * q ^ (2 ^ j - 1)) (q ^ 2 ^ (j + 1))
            (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity))
          / qPochhammerInf (0 * q ^ (2 ^ (j + 1) - 1)) (q ^ 2 ^ (j + 1))
            (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity))) ^ 2 ^ j)
      = 1 := by
  calc (∏' j : ℕ, (qPochhammerInf (0 * q ^ (2 ^ j - 1)) (q ^ 2 ^ (j + 1))
              (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity))
            / qPochhammerInf (0 * q ^ (2 ^ (j + 1) - 1)) (q ^ 2 ^ (j + 1))
              (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity))) ^ 2 ^ j)
        = qPochhammerInf 0 q hq :=
          MetaMathlibExt.tprod_qPochhammer_shifted_twoAdic 0 q hq
    _ = 1 := qPochhammerInf_zero_left q hq

/-- At `q = 0` both sides evaluate to `1 - a`. -/
example :
    (∏' j : ℕ, (qPochhammerInf ((1 / 2 : ℂ) * 0 ^ (2 ^ j - 1)) (0 ^ 2 ^ (j + 1))
          (norm_zero_dyadic_lt_one (j + 1))
        / qPochhammerInf ((1 / 2 : ℂ) * 0 ^ (2 ^ (j + 1) - 1)) (0 ^ 2 ^ (j + 1))
          (norm_zero_dyadic_lt_one (j + 1))) ^ 2 ^ j) =
      (1 / 2 : ℂ) := by
  calc (∏' j : ℕ, (qPochhammerInf ((1 / 2 : ℂ) * 0 ^ (2 ^ j - 1)) (0 ^ 2 ^ (j + 1))
            (norm_zero_dyadic_lt_one (j + 1))
          / qPochhammerInf ((1 / 2 : ℂ) * 0 ^ (2 ^ (j + 1) - 1)) (0 ^ 2 ^ (j + 1))
            (norm_zero_dyadic_lt_one (j + 1))) ^ 2 ^ j)
        = qPochhammerInf (1 / 2) 0 (by simp) :=
          MetaMathlibExt.tprod_qPochhammer_shifted_twoAdic (1 / 2) 0 (by simp)
    _ = 1 / 2 := by
        have h1 : HasProd (fun n : ℕ => 1 - (1 / 2 : ℂ) * (0 : ℂ) ^ n)
            (1 - (1 / 2 : ℂ) * (0 : ℂ) ^ 0) :=
          hasProd_single 0 (fun b hb => by simp only [zero_pow hb, mul_zero, sub_zero])
        have huv := (hasProd_qPochhammerInf (1 / 2 : ℂ) 0 (by simp)).unique h1
        simpa only [pow_zero, mul_one, sub_half] using huv

end MathlibExtTest.Combinatorics.Enumerative.IndexFactorizationMultisectionTprodQPochhammerShiftedTwoAdic
