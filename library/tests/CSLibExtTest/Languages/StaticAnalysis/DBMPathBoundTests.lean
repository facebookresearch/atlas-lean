/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Languages.StaticAnalysis.DBMPathBound
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the path-weight bound on difference-bound matrices -/

namespace Cslib.StaticAnalysis.DBMPathBoundTests

open Cslib.StaticAnalysis

/- The constraints `x₁ - x₀ ≤ 3` and `x₀ - x₁ ≤ -1` over `ℚ`, with zero diagonal. -/
private def m : Matrix (Fin 2) (Fin 2) (WithTop ℚ) :=
  ![![((0 : ℚ) : WithTop ℚ), ((3 : ℚ) : WithTop ℚ)],
    ![((-1 : ℚ) : WithTop ℚ), ((0 : ℚ) : WithTop ℚ)]]

/- The point `(0, 2)`. -/
private def s : Fin 2 → ℚ := ![0, 2]

/- The point `(0, 2)` satisfies every constraint of `m`. -/
private theorem sat (i j : Fin 2) (c : ℚ) (h : m i j = c) : s j - s i ≤ c := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, m, s, Matrix.cons_val_zero, Matrix.cons_val_one,
      WithTop.coe_inj] at h ⊢ <;> norm_num [← h]

/- Along the cycle `0 → 1 → 0` the bound reads `s 0 - s 0 ≤ 3 + (-1)`. -/
example : ((s 0 - s 0 : ℚ) : WithTop ℚ) ≤ rationalDBMPathWeight m [0, 1, 0] :=
  dbm_path_weight_bounds_endpoint_difference.1 2 (by norm_num) m s (mem_dbmDomain_iff.mpr sat)
    [0, 1, 0]
    (by simp) (by simp) (by
      intro r hr
      match r, hr with
      | 0, _ => simp [m]
      | 1, _ => simp [m])

/- The weight of that cycle is `2`. -/
example : rationalDBMPathWeight m [0, 1, 0] = ((2 : ℚ) : WithTop ℚ) := by
  change ((3 : ℚ) : WithTop ℚ) + (((-1 : ℚ) : WithTop ℚ) + 0) = _
  rw [add_zero, ← WithTop.coe_add, WithTop.coe_inj]
  norm_num

/- Over `ℝ`, one finite edge `i → j` gives back its own constraint. -/
example (n : ℕ) (hn : 1 ≤ n) (m : Matrix (Fin n) (Fin n) (WithTop ℝ)) (s : Fin n → ℝ)
    (hs : s ∈ dbmDomain m) (i j : Fin n) (hij : m i j ≠ ⊤) :
    ((s j - s i : ℝ) : WithTop ℝ) ≤ realDBMPathWeight m [i, j] :=
  dbm_path_weight_bounds_endpoint_difference.2 n hn m s hs [i, j] (by simp) (by simp) (by
    intro r hr
    obtain rfl : r = 0 := by simp at hr; omega
    simpa using hij)

end Cslib.StaticAnalysis.DBMPathBoundTests
