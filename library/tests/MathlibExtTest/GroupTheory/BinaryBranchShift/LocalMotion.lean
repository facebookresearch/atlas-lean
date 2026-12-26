/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.LocalMotion

/-! A subgroup of the full group normalized by the full group and containing the swap has a
nonidentity element supported on the right. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example (N : Subgroup (⊤ : Subgroup Γ)) (hs : Stable ⊤ N)
    (ha : (⟨gen a, Subgroup.mem_top _⟩ : (⊤ : Subgroup Γ)) ∈ N) :
    ∃ x ∈ N, x ∈ rigid ⊤ [true] ∧ x.val ≠ 1 := by
  apply hs.localize ha
  change act (gen a) [true] ≠ [true]
  simp [act_cons, pass]
