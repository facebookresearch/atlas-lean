/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.ShiftGram
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover
open scoped BigOperators

example : shiftTest 5 id ({0, 2} : Finset ℕ) 2 = -3/5 := by
  norm_num [shiftTest]

-- The missing root contributes twice, the other common root once.
example : shiftLoad 7 ({1} : Finset ℕ) {1, 2} {1, 2, 3} = 3/7 := by
  norm_num [shiftLoad]

example : Real.exp (1/100 - 100 * (1/100)^2) ≤
    1 + (𝔼 x : Fin 100, shiftTest 100 id {0} x) +
      (𝔼 x : Fin 100, shiftTest 100 id {0} x) +
      (𝔼 x : Fin 100, shiftTest 100 id {0} x * shiftTest 100 id {0} x) := by
  have h := shiftGram (k := 1) (r := 100) (B := ∅) le_rfl (by norm_num)
    (by norm_num : (100 : ℝ) - 1 ≤ Fintype.card (Fin 100)) (by norm_num)
    Function.injective_id Function.injective_id (by simp) {0} {0} (by simp) (by simp)
  simpa only [id_eq, shiftLoad, sum_singleton, notMem_empty, ite_false, mem_singleton,
    not_false_eq_true, and_self, ite_true, zero_add] using h.2.1
