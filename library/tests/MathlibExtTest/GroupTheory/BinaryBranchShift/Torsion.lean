/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.Torsion

/-! Powers of a swap followed by a directed step. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example : ∃ k : ℕ, (gen a * gen b) ^ 2 ^ k = 1 := torsion _

example : (gen a * gen d) ^ 4 = 1 := by
  have h : root ((gen a * gen d) ^ 2) false = false := by simp [pow_two, pass]
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  apply split_ext ((sec_pow h 2 false).1.trans (root_one _).symm)
  intro i
  rw [(sec_pow h _ _).2]
  cases i <;> simp [pow_two, pass, part]
