/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.PotentialGluing
import Mathlib.Analysis.Convex.PathConnected

open PotentialGluing Set Metric

-- Empty overlap imposes no constraint on the normalization of the second potential.
example : ∃ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Iio 0 ∪ Ioi 0) ∧ F (-1) = 2 ∧ F 1 = 9 := by
  obtain ⟨F, hF, h₁, h₂, -, -⟩ := exists_potential_of_shift (U := Iio (0 : ℝ)) (V := Ioi 0)
    (f := fun _ => (2 : ℝ)) (g := fun _ => (5 : ℝ)) (c := 4) (k := 2)
    isOpen_Iio isOpen_Ioi contDiffOn_const contDiffOn_const (fun _ hx => (hx.1.asymm hx.2).elim)
  exact ⟨F, hF, h₁ (by norm_num : (-1 : ℝ) ∈ Iio 0),
    (h₂ (by norm_num : (1 : ℝ) ∈ Ioi 0)).trans (by norm_num)⟩

-- The reverse implication glues affine translates on overlapping open intervals.
example : ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Iio 2 ∪ Ioi 0) ∧
    EqOn (fderiv ℝ F) (fderiv ℝ (fun x : ℝ => x + 3)) (Iio 2) ∧
    EqOn (fderiv ℝ F) (fderiv ℝ id) (Ioi 0) := by
  apply (exists_potential_iff_constant_shift (k := 1) (by decide) isOpen_Iio isOpen_Ioi
    isPreconnected_Iio isPreconnected_Ioi (contDiffOn_id.add contDiffOn_const) contDiffOn_id).mpr
  exact ⟨3, fun _ _ => rfl⟩

-- The forward implication rules out gluing the identity differential with the zero differential.
example : ¬ ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (univ ∪ univ) ∧
    EqOn (fderiv ℝ F) (fderiv ℝ id) univ ∧
    EqOn (fderiv ℝ F) (fderiv ℝ (fun _ : ℝ => (0 : ℝ))) univ := by
  intro h
  obtain ⟨c, hc⟩ := (exists_potential_iff_constant_shift (k := 1) (by decide) isOpen_univ
    isOpen_univ isPreconnected_univ isPreconnected_univ contDiffOn_id contDiffOn_const).mp h
  have h0 := hc (x := (0 : ℝ)) (by simp)
  have h1 := hc (x := (1 : ℝ)) (by simp)
  simp only [id_eq, zero_add] at h0 h1; linarith

-- The textbook theorem remembers the differential on both patches, not only on their overlap.
example : let U : Set (Fin 2 → ℝ) := ball 0 1
    let V : Set (Fin 2 → ℝ) := univ
    let f := fun x : Fin 2 → ℝ => x 1
    let g := fun x : Fin 2 → ℝ => x 1 + 7
    ∃ F, ContDiffOn ℝ 2 F (U ∪ V) ∧ EqOn (fderiv ℝ F) (fderiv ℝ f) U ∧
        EqOn (fderiv ℝ F) (fderiv ℝ g) V := by
  apply exists_twice_differentiable_potential isOpen_ball isOpen_univ
  · rw [inter_univ]; exact (convex_ball _ _).isPathConnected ⟨0, mem_ball_self zero_lt_one⟩
  · fun_prop
  · fun_prop
  · exact fun _ _ => (fderiv_add_const (𝕜 := ℝ) (f := fun x : Fin 2 → ℝ => x 1) (7 : ℝ)).symm
