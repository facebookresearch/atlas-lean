/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.WordWeight

/-! Cancellation, the two section weights, and the short test list. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example : red [a, b, idle, c, d, a] = [] := by decide
example : eval [a, b, idle, c, d, a] = 1 := (eval_red _).symm.trans (by rfl)
example : mass [a, c] + 1 = weight [a, c] := by decide
example : mass [d, a, b] = weight [d, a, b] + 1 := by decide
example : [a, c, a, d, a, b] ∈ tails 3 :=
  Reduced.mem_tails ⟨false, by simp [Alternating, Letter.live]⟩ (by decide)
example : (tails 3).length = 158 := by decide +kernel
