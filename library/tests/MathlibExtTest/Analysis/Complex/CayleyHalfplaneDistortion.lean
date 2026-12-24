/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.CayleyHalfplaneDistortion

open Complex Set CayleyHalfplaneDistortion

private noncomputable abbrev F (z : ℂ) := (z - I) / (z + I)
private noncomputable abbrev G (w : ℂ) := I * (1 + w) / (1 - w)

-- Both coordinates at a noncentral point; the sign of the imaginary part fixes the convention.
example : (F (1 + I)).re = 1 / 5 ∧ (F (1 + I)).im = -2 / 5 := by
  obtain ⟨-, -, -, -, -, hc⟩ := coordinate_equivalence
  obtain ⟨hr, hi⟩ := hc (1 + I) (by simp)
  exact ⟨hr.trans (by norm_num), hi.trans (by norm_num)⟩

-- Round trips from each side, not merely the forward image inclusion.
example : G (F (2 * I)) = 2 * I ∧ F (G 0) = 0 := by
  obtain ⟨-, hL, hR, -⟩ := coordinate_equivalence
  exact ⟨hL (by simp), hR (by simp)⟩

-- The distance identity includes one point on the real boundary.
example : dist (F 0) (F I) = 1 := by
  have h := dist_image (z := 0) (w := I) (by simp) (by simp)
  change dist (F 0) (F I) = _ at h
  rw [h, ← two_mul I]; norm_num [norm_mul]

-- On the region of imaginary part at least one, 1/2 works and 1/4 does not.
example : (∀ z w : ℂ, 1 ≤ z.im → 1 ≤ w.im → dist (F z) (F w) ≤ (1 / 2) * dist z w) ∧
    ¬ (∀ z w : ℂ, 1 ≤ z.im → 1 ≤ w.im → dist (F z) (F w) ≤ (1 / 4) * dist z w) := by
  obtain ⟨h, hmin⟩ := isLeast_lipschitz (b := 1) zero_le_one
  refine ⟨?_, fun hsmall => ?_⟩
  · intro z w hz hw; exact (h z w hz hw).trans_eq (by norm_num)
  · have H := hmin (a := (1 / 4 : ℝ)) hsmall
    norm_num at H
