/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.SwapConnector

/-! A swap at the same position as two different directed letters. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example (H : Subgroup Γ) (p : Γ) (ha : Edge H p (gen a) p)
    (hb : Edge H p (gen b) p) (hd : Edge H p (gen d) p) : Tame H :=
  tame_common (all_directed rfl rfl (by decide) hb hd) (arm_one.mpr ha)
