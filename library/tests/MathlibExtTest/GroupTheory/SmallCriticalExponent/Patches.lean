/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallCriticalExponent.Patches

open MathlibExt.LocalIncrement Metric Filter

example : ∃ B : ℝ → ℝ, Continuous B ∧ 0 < B 0 ∧ B 1 = 0 := by
  obtain ⟨B, hB, hn, _, hp, _⟩ := orbit_bump (G := Unit) (fun _ => Homeomorph.refl ℝ)
    (fun _ _ _ => contDiff_id) (fun _ _ _ => ⟨Finset.univ, by simp⟩) 0 zero_lt_one
  refine ⟨B, hB, (hp 0).mpr ⟨1, 0, mem_ball_self zero_lt_one, rfl⟩, ?_⟩
  apply le_antisymm _ (hn 1)
  apply le_of_not_gt
  rw [hp]
  rintro ⟨g, v, hv, he⟩
  change v = 1 at he
  simp [he] at hv
