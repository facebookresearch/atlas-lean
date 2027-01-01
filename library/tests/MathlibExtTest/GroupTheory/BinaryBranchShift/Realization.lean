/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.Realization

/-! Transport a loop along a swap, and follow the opposite sheet. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example (H : Subgroup Γ) (p : Γ)
    (h : Edge H (p * gen a) (gen b) (p * gen a)) : Edge H p (gen a * gen b * gen a) p := by
  simpa using (edge_right H p (gen a)).transport h

example (H : Subgroup Γ) (p q : Γ) (h : Position H true p false q) :
    Position H true (p * gen a) true q := h.swap
