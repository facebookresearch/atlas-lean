/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.RayConjugation

/-! The section recurrence and its eventual inner action. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

variable {H : Subgroup Γ} [H.FiniteIndex] {s : MulAut H} {D : Cut s} (p : Chart D)

example (h : p.Short) : (p.child true).swapPart = turn p.swapPart :=
  (h.ray_turn 1).2

example : ∃ (n : ℕ) (g : Γ), (p.ray n).aut (gen b) = g⁻¹ * gen b * g := by
  obtain ⟨n, g, hg⟩ := p.inner_on_ray
  exact ⟨n, g, by rw [hg, MulAut.conj_apply, inv_inv]⟩
