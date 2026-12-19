/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RootsContinuity

/-!
# Tests for continuity of polynomial roots

The examples specialize the root-count assertion to a repeated root and to two distinct roots.
-/

open Polynomial MathlibExt.Analysis.RootsContinuityWanted

example : ∃ δ : ℝ, 0 < δ ∧ ∀ g : Polynomial ℂ, g.natDegree = 2 →
    (∀ i ≤ 2, ‖g.coeff i - ((X : Polynomial ℂ) ^ 2).coeff i‖ < δ) →
    (g.roots.filter fun w => ‖w‖ < 1).card = 2 := by
  classical
  obtain ⟨δ, hδ, h⟩ := exists_pos_delta_roots_disc_card ((X : Polynomial ℂ) ^ 2) 2
    (by simp) (by norm_num) 1 (by norm_num) (by
      intro z hz w hw hzw
      have hz0 : z = 0 := by simpa using hz
      have hw0 : w = 0 := by simpa using hw
      exact False.elim (hzw (hz0.trans hw0.symm)))
  refine ⟨δ, hδ, fun g hg hc => ?_⟩
  have hzero := h g hg hc 0 (by simp)
  rw [← count_roots] at hzero
  simpa using hzero

private lemma two_roots (f : Polynomial ℂ) (hf : f.natDegree = 2)
    (hroots : f.roots = {0, 2}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : Polynomial ℂ, g.natDegree = 2 →
      (∀ i ≤ 2, ‖g.coeff i - f.coeff i‖ < δ) →
      (g.roots.filter fun w => ‖w‖ < 1).card = 1 ∧
      (g.roots.filter fun w => ‖w - 2‖ < 1).card = 1 := by
  classical
  obtain ⟨δ, hδ, h⟩ := exists_pos_delta_roots_disc_card f 2 hf (by norm_num)
    1 (by norm_num) (by
      intro z hz w hw hzw
      rw [hroots] at hz hw
      have hz' : z = 0 ∨ z = 2 := by simpa using hz
      have hw' : w = 0 ∨ w = 2 := by simpa using hw
      rcases hz' with rfl | rfl <;> rcases hw' with rfl | rfl
      all_goals first | exact False.elim (hzw rfl) | norm_num [norm_sub_rev])
  refine ⟨δ, hδ, fun g hg hc => ?_⟩
  have hzero := h g hg hc 0 (by simp [hroots])
  have hfour := h g hg hc 2 (by simp [hroots])
  rw [← count_roots, hroots] at hzero hfour
  simpa using And.intro hzero hfour

example : ∃ δ : ℝ, 0 < δ ∧ ∀ g : Polynomial ℂ, g.natDegree = 2 →
    (∀ i ≤ 2, ‖g.coeff i -
      (C 3 * ((X : Polynomial ℂ) * (X - C 2))).coeff i‖ < δ) →
    (g.roots.filter fun w => ‖w‖ < 1).card = 1 ∧
    (g.roots.filter fun w => ‖w - 2‖ < 1).card = 1 := by
  classical
  apply two_roots
  · rw [natDegree_C_mul (by norm_num : (3 : ℂ) ≠ 0),
      natDegree_mul X_ne_zero (X_sub_C_ne_zero 2)]
    simp
  · rw [roots_C_mul _ (by norm_num : (3 : ℂ) ≠ 0), roots_mul (by
      exact mul_ne_zero X_ne_zero (X_sub_C_ne_zero 2)), roots_X, roots_X_sub_C]
    rfl
