/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92.Boxes

open NumberField NumberField.RadicalTower Module

-- At the empty product the single length is required to be strictly positive.
example : ∃ d : ℝ, 0 < d ∧ ∃ w : 𝓞 ℚ, ‖(algebraMap ℚ ℂ) w‖ = d := by
  obtain ⟨_, _, W, d, hd, _, _, _, he, _, _, hn⟩ :=
    translation_boxes (K := ℚ) (M := 1) (B := 1) one_pos one_pos (by simp)
      (algebraMap ℚ ℂ) (RingEquiv.refl _) (by intro x; simp) ∅ (by simp) (by simp)
  have hw : W.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hn
  obtain ⟨w, h⟩ := hw
  exact ⟨d, hd, w, he w h⟩

#print axioms NumberField.RadicalTower.translation_boxes
