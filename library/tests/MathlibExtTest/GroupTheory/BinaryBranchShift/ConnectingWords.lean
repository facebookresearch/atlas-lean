/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.ConnectingWords

/-! Check three arms from a common position for the full group, then use three loops in an
arbitrary subgroup. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example : Joined ⊤ b c 1 :=
  ⟨1, [], [a], [b], trivial, trivial, trivial, by decide⟩

example (H : Subgroup Γ) (p q s : Γ)
    (h : Edge H p (gen d) p) (k : Edge H q (gen b) q)
    (e : Edge H s (gen a) s) : Tame H := tame_three h k e rfl rfl (by decide)
