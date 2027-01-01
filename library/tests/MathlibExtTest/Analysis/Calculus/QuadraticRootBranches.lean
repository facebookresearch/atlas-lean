/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.QuadraticRootBranches

open QuadraticRootBranches Set

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  have h := Real.sqrt_mul_self (show (0 : ℝ) ≤ 2 by norm_num)
  norm_num at h ⊢; exact h

-- The pointwise classification works in both directions at z² - 1 = 0.
example (z : ℝ) : z ^ 2 - 1 = 0 ↔ z = -1 ∨ z = 1 := by
  have H := smooth_ordered_roots.2.2.2 ((0,-1) : ℝ × ℝ) (by norm_num) |>.2 z
  simpa [sub_eq_add_neg, sqrt_four] using H

-- A continuous root of z² + xz on the connected segment 1 ≤ x ≤ 2 cannot start on the
-- zero branch and end on the other branch.
example {r : ℝ × ℝ → ℝ} (hc : ContinuousOn r (Icc (1,0) (2,0)))
    (hroot : ∀ p ∈ Icc (1,0) (2,0), (r p) ^ 2 + p.1 * r p + p.2 = 0)
    (hstart : r (1,0) = 0) : r (2,0) = 0 := by
  have hle : ((1,0) : ℝ × ℝ) ≤ (2,0) := ⟨by norm_num, le_rfl⟩
  have hp (p : ℝ × ℝ) (h : p ∈ Icc (1,0) (2,0)) : 0 < p.1 ^ 2 - 4 * p.2 := by
    have hy : p.2 = 0 := le_antisymm h.2.2 h.1.2
    rw [hy]; nlinarith [show 1 ≤ p.1 from h.1.1, sq_nonneg (p.1 - 1)]
  have hpre : IsPreconnected (Icc ((1,0) : ℝ × ℝ) (2,0)) := by
    rw [Icc_prod_eq]; exact isPreconnected_Icc.prod isPreconnected_Icc
  rcases continuous_root_cannot_switch hpre (fun p h => (hp p h).ne') hc hroot with h | h
  · have H := h (left_mem_Icc.mpr hle)
    norm_num [hstart] at H
  · have H := h (right_mem_Icc.mpr hle); norm_num [sqrt_four] at H; exact H

-- Local branches at (0,-1) classify even a root exactly at the center.
example : ∃ (V : Set (ℝ × ℝ)) (L H : ℝ × ℝ → ℝ), (0,-1) ∈ V ∧ ContDiffOn ℝ 1 L V ∧
    ContDiffOn ℝ 1 H V ∧ L (0,-1) < H (0,-1) ∧ (1 = L (0,-1) ∨ 1 = H (0,-1)) := by
  obtain ⟨V,L,H,-,hm,hL,hH,hc,-⟩ := exists_two_local_root_functions (0,-1) (by norm_num)
    ⟨1, by norm_num⟩
  exact ⟨V,L,H,hm,hL,hH,(hc _ hm).1, ((hc _ hm).2 1).mp (by norm_num)⟩

-- At discriminant zero the two real root values actually coincide.
example (L H : ℝ × ℝ → ℝ) (hl : L (0,0) ^ 2 = 0) (hh : H (0,0) ^ 2 = 0) :
    ¬L (0,0) < H (0,0) := by simp_all
