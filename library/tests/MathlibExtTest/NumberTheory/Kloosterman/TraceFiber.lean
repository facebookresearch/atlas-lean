/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.TraceFiber

/-! # Tests of the trace fiber bound -/

open Finset MetaMathlibExt.Kloosterman

-- Two mutually inverse points lie in the same trace fiber. Use multiplicity two.
example : ({2, 7} : Finset (ZMod 13)).card * 2 ≤ 1 + 13 * 2 + 2 * 13 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine traceFiber (m := 0) (H := 2) (p := 13) (a := 1) (b := 1) (t := 9)
    one_ne_zero (by rw [ZMod.card]; rfl) (by decide) (by decide) _ ?_
  simp only [mem_insert, mem_singleton, zero_add, range_one, sum_singleton]
  let h : (2 : ZMod 13) * 7 = 1 := by decide
  rintro x (rfl | rfl)
  · rw [inv_eq_of_mul_eq_one_right h, pow_zero, pow_one]
    decide
  · rw [inv_eq_of_mul_eq_one_right ((mul_comm ..).trans h), pow_zero, pow_one]
    decide

-- A singleton in characteristic two, allowing zero inverse coefficient.
example : ({1} : Finset (ZMod 2)).card * 1 ≤ 1 + 2 * 4 + 2 * 2 := by
  refine traceFiber (m := 0) (H := 4) (p := 2) (a := 1) (b := 0) (t := 1)
    one_ne_zero (by rw [ZMod.card]; rfl) (by decide) (by decide) _ ?_
  simp
