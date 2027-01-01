/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.DifferenceCycle

/-! The third coordinate advances to the fourth. The difference persists at time nine. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example (x : Fin 4 → Γ) : shift x 2 = x 3 := shift_apply _ _

example : ∃ x : Fin 4 → Γ, (fun y => y⁻¹ * shift y)^[9] x ≠ 1 := by
  obtain ⟨x, hx⟩ := persistent_difference
  exact ⟨x, hx 9⟩
