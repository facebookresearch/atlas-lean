/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MovingSofa.FiveTurnBound.CornerEnvelopes

/-! # A singleton horizontal projection with five equal crossings -/

namespace MovingSofa.FiveTurnBound

example : MeasureTheory.volume (({0} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1) ≤
    ENNReal.ofReal (237 / 100) := by
  refine volume_le_of_corners _ (isConnected_singleton.prod (isConnected_Icc zero_le_one))
    (fun _ hz => hz.2) (fun _ => 1) (fun _ => 1) ?_
  intro i z hz
  have hx : z.1 = 0 := hz.1
  have h : ∀ j, 1 ≤ (rising j).2 ∧ 1 ≤ (falling j).2 := by decide +kernel
  have hr : (1 : ℝ) ≤ (rising i.succ).2 := by exact_mod_cast (h _).1
  have hl : (1 : ℝ) ≤ (falling i.castSucc).2 := by exact_mod_cast (h _).2
  simp only [hx, mul_zero, neg_zero, zero_add, max_self]
  exact ⟨(sub_nonpos.mpr hr).trans hz.2.1, (sub_nonpos.mpr hl).trans hz.2.1, hz.2.2⟩

end MovingSofa.FiveTurnBound
