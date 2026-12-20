/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.EmpiricalEntropyCounts

/-!
# Tests for `MathlibExt.InformationTheory.EmpiricalEntropyCounts`

`countLogCount` is evaluated from its definition on three families of length three: one value
repeated twice (`2 log 2`), all values distinct (`0`) and one value three times (`3 log 3`). The
first two values differ, so the sum depends on the counts, and none equals the sum `3` of the
counts or `3 log 3` for every family. The coarsening and closed-form theorems are applied to
concrete families.
-/

@[expose] public section

namespace MathlibExtTest.InformationTheory.EmpiricalEntropyCounts

open Finset Real _root_.InformationTheory

/-- A family of length three with one value repeated. -/
def twoOne : Fin 3 → Fin 3 := ![0, 0, 1]

/-- A family of length three with three distinct values. -/
def distinct : Fin 3 → Fin 3 := ![0, 1, 2]

/-- A constant family of length three. -/
def constant : Fin 3 → Fin 3 := ![0, 0, 0]

/-- `countLogCount ![0, 0, 1] = 2 log 2`, computed from the definition. -/
theorem countLogCount_twoOne : countLogCount twoOne = 2 * log 2 := by
  have himg : univ.image twoOne = {0, 1} := by decide
  have h0 : #{i | twoOne i = 0} = 2 := by decide
  have h1 : #{i | twoOne i = 1} = 1 := by decide
  rw [countLogCount, himg, sum_pair (by decide), h0, h1]
  simp

/-- `countLogCount ![0, 1, 2] = 0`, computed from the definition. -/
theorem countLogCount_distinct : countLogCount distinct = 0 := by
  have himg : univ.image distinct = {0, 1, 2} := by decide
  have h0 : #{i | distinct i = 0} = 1 := by decide
  have h1 : #{i | distinct i = 1} = 1 := by decide
  have h2 : #{i | distinct i = 2} = 1 := by decide
  rw [countLogCount, himg, sum_insert (by decide), sum_pair (by decide), h0, h1, h2]
  simp

/-- `countLogCount ![0, 0, 0] = 3 log 3`, computed from the definition. -/
theorem countLogCount_constant : countLogCount constant = 3 * log 3 := by
  have himg : univ.image constant = {0} := by decide
  have h0 : #{i | constant i = 0} = 3 := by decide
  rw [countLogCount, himg, sum_singleton, h0]
  simp

/-- The count-log-count sum separates a repeated value from distinct values. -/
example : countLogCount twoOne ≠ countLogCount distinct := by
  rw [countLogCount_twoOne, countLogCount_distinct]
  have : 0 < log 2 := log_pos (by norm_num)
  positivity

/-- The count-log-count sum is not the sum `3` of the counts. -/
example : countLogCount twoOne ≠ 3 := by
  rw [countLogCount_twoOne]
  have : log 2 < 1 := by
    have := log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    linarith
  linarith

/-- The count-log-count sum is not `N log N` for every family. -/
example : countLogCount distinct ≠ 3 * log 3 := by
  rw [countLogCount_distinct]
  have : 0 < log 3 := log_pos (by norm_num)
  linarith

/-- Coarsening `![0, 0, 1]` to the constant family does not decrease the sum. -/
example : countLogCount twoOne ≤ countLogCount constant := by
  refine countLogCount_le_of_ker_le ?_
  rw [Setoid.le_def]
  intro i j _
  rw [Setoid.ker_def]
  fin_cases i <;> fin_cases j <;> rfl

/-- The closed form on `![0, 0, 1]`: the empirical entropy is `log 3 - (2 / 3) log 2`. -/
example : -∑ z ∈ univ.image twoOne, (#{i | twoOne i = z} / Fintype.card (Fin 3) : ℝ) *
    log (#{i | twoOne i = z} / Fintype.card (Fin 3) : ℝ) = log 3 - 2 / 3 * log 2 := by
  rw [neg_sum_div_mul_log_div_eq, countLogCount_twoOne, Fintype.card_fin]
  push_cast
  ring

end MathlibExtTest.InformationTheory.EmpiricalEntropyCounts
