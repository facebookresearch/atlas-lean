/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MovingSofa.FiveTurnBound.RegionIntegral

/-! # An open diagonal segment and a tilted strip -/

namespace MovingSofa.FiveTurnBound

example : MeasureTheory.volume ((fun t : ℝ => (t, t)) '' Set.Ioo (0 : ℝ) 1) = 0 := by
  have h : IsConnected (Set.Ioo (0 : ℝ) 1) := isConnected_Ioo zero_lt_one
  refine le_antisymm ?_ bot_le
  refine le_trans ?_ (le_of_eq ENNReal.ofReal_zero)
  refine volume_le_of_connected _ (h.image _ (continuous_id.prodMk continuous_id).continuousOn)
    0 1 ?_ id id continuous_id continuous_id ?_ 0 ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨ht.1.le, ht.2.le⟩
  · rintro _ ⟨t, _, rfl⟩
    exact ⟨le_rfl, le_rfl⟩
  · intro l r _
    simp

example : MeasureTheory.volume {z : ℝ × ℝ |
    z.2 ∈ Set.Icc (0 : ℝ) 1 ∧ z.1 ∈ Set.Icc (z.2 - 1) z.2} ≤ 1 := by
  simpa using volume_le_horizontal {z : ℝ × ℝ |
    z.2 ∈ Set.Icc (0 : ℝ) 1 ∧ z.1 ∈ Set.Icc (z.2 - 1) z.2} id continuous_id 1 zero_le_one
      (fun _ hz => hz)

end MovingSofa.FiveTurnBound
