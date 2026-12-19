/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.BufferCapacity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Tests for the buffer capacity of one acid–base pair -/

namespace DomainsTest.Biology.Biochemistry.BufferCapacity

open WantedExt.Biology.BufferCapacityWanted

/-- `log₁₀ (1 / 100) = -2`: the hydrogen-ion concentration `1 / 100` has pH 2. -/
private lemma logb_hundredth : Real.logb 10 (1 / 100) = -2 := by
  rw [show (1 / 100 : ℝ) = 10 ^ (-2 : ℝ) by norm_num [Real.rpow_neg],
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- `log₁₀ (1 / 10) = -1`: the concentration `1 / 10` has pH (or pKa) 1. -/
private lemma logb_tenth : Real.logb 10 (1 / 10) = -1 := by
  rw [show (1 / 10 : ℝ) = 10 ^ (-1 : ℝ) by norm_num [Real.rpow_neg],
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- Away from `pKa`, at pH 2 and pKa 1 with `[HA] = 1`, `[A⁻] = 10` and `C = 11`, the
deprotonated-fraction form gives `β = ln 10 * 11 * (10 / 11) * (1 / 11) = ln 10 * 10 / 11`. -/
example : bufferCapacity 11 1 2 = Real.log 10 * 10 / 11 := by
  have h := buffer_capacity_one_pair (Ka := 1 / 10) (h := 1 / 100) (HA := 1) (A := 10)
    (C := 11) (pH := 2) (pKa := 1) (by norm_num) (by norm_num)
    (by rw [logb_hundredth]; norm_num) (by rw [logb_tenth]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [h.1]
  ring

/-- On the same instance the two closed forms agree: the deprotonated-fraction form equals the
`Ka * h / (Ka + h)^2` form. -/
example : Real.log 10 * 11 * (10 / 11) * (1 - 10 / 11)
    = Real.log 10 * 11 * (1 / 10) * (1 / 100) / ((1 / 10) + (1 / 100)) ^ 2 := by
  have h := buffer_capacity_one_pair (Ka := 1 / 10) (h := 1 / 100) (HA := 1) (A := 10)
    (C := 11) (pH := 2) (pKa := 1) (by norm_num) (by norm_num)
    (by rw [logb_hundredth]; norm_num) (by rw [logb_tenth]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact h.1.symm.trans h.2.1

/-- The capacity at pH 2 is below the maximum at `pKa = 1`: maximality on a point off `pKa`. -/
example : bufferCapacity 11 1 2 ≤ bufferCapacity 11 1 1 := by
  have h := buffer_capacity_one_pair (Ka := 1 / 10) (h := 1 / 100) (HA := 1) (A := 10)
    (C := 11) (pH := 2) (pKa := 1) (by norm_num) (by norm_num)
    (by rw [logb_hundredth]; norm_num) (by rw [logb_tenth]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact h.2.2.1 2

/-- The maximum value at `pKa = 1` with `C = 11` is `ln 10 * 11 / 4`. -/
example : bufferCapacity 11 1 1 = Real.log 10 * 11 / 4 := by
  have h := buffer_capacity_one_pair (Ka := 1 / 10) (h := 1 / 100) (HA := 1) (A := 10)
    (C := 11) (pH := 2) (pKa := 1) (by norm_num) (by norm_num)
    (by rw [logb_hundredth]; norm_num) (by rw [logb_tenth]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact h.2.2.2.1

/-- Corollary: at `h = Ka` the protonated and deprotonated concentrations agree. -/
example {Ka HA A C pKa : ℝ} (hKa : 0 < Ka) (hpKa : pKa = -Real.logb 10 Ka)
    (heq : Ka * A = Ka * HA) (hC : HA + A = C) (hC₀ : 0 < C) : HA = A :=
  (buffer_capacity_one_pair hKa hKa hpKa hpKa heq hC hC₀).2.2.2.2 rfl

end DomainsTest.Biology.Biochemistry.BufferCapacity
