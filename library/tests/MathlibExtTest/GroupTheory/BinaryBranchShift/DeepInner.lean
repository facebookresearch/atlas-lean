/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.DeepInner

/-! For a cut on a finite-index subgroup, each sufficiently deep vertex admits a chart whose
section map squares to the identity. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example {H : Subgroup Γ} [H.FiniteIndex] {s : MulAut H} (D : Cut s) :
    ∃ n : ℕ, ∀ v : List Bool, n ≤ v.length →
      ∃ p : Chart D, p.src = v ∧ ∀ x, p.aut (p.aut x) = x := by
  obtain ⟨n, hn⟩ := Chart.deep_inner D
  refine ⟨n, fun v hv => ?_⟩
  obtain ⟨p, _, he, ⟨i, rfl⟩, hp⟩ := hn v hv
  refine ⟨p, he, fun x => ?_⟩
  rw [hp, ← MulAut.mul_apply, ← map_mul, inv_gen, gen_sq, map_one]
  rfl
