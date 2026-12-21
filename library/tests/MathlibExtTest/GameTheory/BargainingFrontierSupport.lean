/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BargainingFrontierSupport
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! # Tests for the supporting-line characterization of Nash bargaining -/

open Set MathlibExt.GameTheory.BargainingFrontier

-- The two pieces have slopes -1/2 and -2. The required support at their corner has slope -1.
private noncomputable def corner (x : ℝ) : ℝ := min (1 - x / 2) (2 - 2 * x)

private theorem corner_support : HasNashSupport corner (2 / 3) := by
  refine ⟨by norm_num, by norm_num, fun x _ => ?_⟩
  have h : corner (2 / 3) = 2 / 3 := by norm_num [corner]
  rw [h]
  by_cases hx : x ≤ 2 / 3
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

example : ∀ u ∈ Icc 0 1, ∀ v ∈ Icc 0 (corner u),
    u * v ≤ 4 / 9 ∧ (u * v = 4 / 9 ↔ u = 2 / 3 ∧ v = 2 / 3) := by
  have hseg (a b : ℝ) : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => a - b * x) := by
    refine ⟨convex_Icc .., ?_⟩
    intro x _ y _ r s _ _ hrs
    simp only [smul_eq_mul]
    linear_combination a * hrs
  have hf : ConcaveOn ℝ (Icc 0 1) corner := by
    unfold corner
    simpa [Pi.inf_def, div_eq_inv_mul] using (hseg 1 (1 / 2)).inf (hseg 2 2)
  have hd : AntitoneOn corner (Icc 0 1) := by
    intro x _ y _ hxy
    exact min_le_min (by linarith) (by linarith)
  obtain ⟨U, _, _, hs, hmax, _⟩ := exists_unique_nash_support hf
    (by unfold corner; fun_prop) hd (by norm_num [corner]) (by norm_num [corner])
  have := (hs _).mp corner_support
  subst U
  norm_num [corner] at hmax ⊢
  exact hmax

-- On the straight frontier, the selected slope is the ordinary derivative.
example : ∃ U ∈ Ioo (0 : ℝ) 1, deriv (fun x : ℝ => 1 - x) U = -(1 - U) / U := by
  have hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => 1 - x) :=
    (concaveOn_const (1 : ℝ) (convex_Icc ..)).sub (convexOn_id (convex_Icc ..))
  obtain ⟨U, hu, _, _, _, hder⟩ := exists_unique_nash_support hf (by fun_prop)
    (fun _ _ _ _ hxy => by linarith) (by norm_num) (by norm_num)
  exact ⟨U, hu, (hder U hu (by fun_prop)).mpr rfl⟩
