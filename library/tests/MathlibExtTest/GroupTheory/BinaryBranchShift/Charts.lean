/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.Charts

/-! Check the section of the image of `b` at the child matching one in a chart of a finite-
index subgroup. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example {H : Subgroup Γ} [H.FiniteIndex] {s : MulAut H} {D : Cut s} (c : Chart D) :
    sec (c.aut (gen b)) (c.bit true) = (c.child true).aut (gen Letter.c) := by
  simpa [part] using c.sec_aut (g := gen b) (by simp [pass]) true

example (s : MulAut branch) : Nonempty (Cut s) := has_cut s
