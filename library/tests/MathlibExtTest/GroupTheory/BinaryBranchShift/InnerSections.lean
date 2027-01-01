/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.InnerSections

/-! Restrict a conjugation by the root swap, which has trivial sections. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example {H : Subgroup Γ} [H.FiniteIndex] {s : MulAut H} {D : Cut s}
    (p : Chart D) (h : p.aut = MulAut.conj (gen a)⁻¹) (i : Bool) :
    (p.child i).aut = 1 := by
  simpa [part] using Chart.inner_child h i
