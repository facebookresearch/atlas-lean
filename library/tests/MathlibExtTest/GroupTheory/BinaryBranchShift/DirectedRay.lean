/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.DirectedRay

/-! Combine contraction on the source ray with identification of the
fixed letters. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example {H : Subgroup Γ} [H.FiniteIndex] {s : MulAut H} {D : Cut s} (p : Chart D) :
    ∃ n : ℕ, (p.ray n).aut (gen b) = gen b ∧ (p.ray n).bit false = false := by
  obtain ⟨n, hn⟩ := p.ray_short
  exact ⟨n, (hn n le_rfl).fixed.2.1, (hn n le_rfl).fixed_d.2 false⟩

example : gen d ≠ 1 := directed_ne_one (by simp [DirectedLetter])
