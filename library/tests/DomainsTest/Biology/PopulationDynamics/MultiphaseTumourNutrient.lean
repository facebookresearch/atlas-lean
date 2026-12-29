/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MultiphaseTumourNutrient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set Domains.Biology.PopulationDynamics.MultiphaseTumourNutrient

noncomputable section

namespace MultiphaseTumourNutrientTest

private def growth (x : ℝ) : ℝ := if x < 0 then 0 else x * (1 - x)

private lemma growth_lip : PhiLipschitzOn id growth (Icc 0 1) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro x hx y hy
  simp only [growth, ite_eq_right (not_lt.mpr hx.1), ite_eq_right (not_lt.mpr hy.1), id, one_mul]
  calc
    _ = (y - x) ^ 2 * (1 - x - y) ^ 2 := by ring
    _ ≤ (y - x) ^ 2 * 1 ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact sq_le_sq' (by linarith [hx.2, hy.2]) (by linarith [hx.1, hy.1])
    _ = _ := by ring

private def sample : Model where
  m := 1
  m_mem := ⟨zero_lt_one, le_rfl⟩
  Φ := id
  smooth := contDiff_id
  increasing := strictMono_id
  potential_zero := rfl
  δ := 1
  δ_pos := zero_lt_one
  γp := fun | .tumour => 4 | .host => 1
  γd := fun _ => -1
  uptake := fun _ => 2
  γp_pos := by intro a; cases a <;> norm_num
  γd_neg := by intro; norm_num
  uptake_pos := fun _ => zero_lt_two
  fp := fun _ => growth
  fd := fun _ => id
  fp_bdd := by
    intro a
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [growth, ite_eq_right (not_lt.mpr hx.1)]
    exact (mul_le_of_le_one_right hx.1 (sub_le_self 1 hx.1)).trans hx.2
  fd_bdd := by
    intro a
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  fp_nonneg := by
    intro a x hx
    rw [growth, ite_eq_right (not_lt.mpr hx.1)]
    exact mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  fd_nonneg := fun _ _ hx => hx.1
  fp_lip := fun _ => growth_lip
  fd_lip := by
    intro a
    exact ⟨1, zero_le_one, fun x _ y _ => by simp [sq]⟩
  fd_mono := fun _ => monotone_id.monotoneOn _
  fp_zero := by intro; norm_num [growth]
  fd_zero := fun _ => rfl
  fp_max := by intro; norm_num [growth]
  fp_below := by intro a x hx; simp [growth, hx]
  fd_below := fun _ _ hx => hx.le
  fp_above := by
    intro a x hx
    have h := zero_lt_one.trans hx
    rw [growth, ite_eq_right h.not_gt]
    exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr hx.le)
  fd_above := fun _ _ hx => (zero_lt_one.trans hx).le
  gp := fun _ _ => 1
  gd := fun _ _ => 1
  gp_nonneg := fun _ _ => zero_le_one
  gd_nonneg := fun _ _ => zero_le_one
  gp_lip := fun _ => ⟨0, LipschitzWith.const 1⟩
  gd_lip := fun _ => ⟨0, LipschitzWith.const 1⟩
  h := fun _ => abs
  q := fun _ => id
  h_nonneg := fun _ => abs_nonneg
  h_lip := by
    intro a
    refine ⟨1, zero_le_one, ?_⟩
    intro x hx y hy
    simp [abs_of_nonneg hx.1, abs_of_nonneg hy.1, sq]
  q_zero := fun _ => rfl
  q_below := fun _ _ hc => hc.le
  q_nonneg := fun _ _ hc => hc
  q_mono := fun _ => monotone_id.monotoneOn _

example : sample.cellRate .tumour (1 / 2) 1 = 0 ∧ sample.cellRate .host (1 / 2) 1 = -3 / 4 := by
  norm_num [sample, Model.cellRate, growth]

example : sample.cellRate .host 0 2 = 0 ∧ sample.cellRate .host 1 2 < 0 := by
  exact ⟨by norm_num [sample, Model.cellRate, growth], (sample.cellRate_sign .host 1 2).2 le_rfl⟩

example : 0 ≤ sample.cellRate .tumour (-1) 0 ∧ sample.cellRate .tumour 2 0 < 0 := by
  exact ⟨(sample.cellRate_sign .tumour (-1) 0).1 (by norm_num),
    (sample.cellRate_sign .tumour 2 0).2 (by norm_num [sample])⟩

example : 0 ≤ sample.nutrientRate .host (-2) (-1) ∧ sample.nutrientRate .host (-2) 3 ≤ 0 := by
  exact ⟨(sample.nutrientRate_sign .host (-2) (-1)).1 (by norm_num),
    (sample.nutrientRate_sign .host (-2) 3).2 (by norm_num)⟩

example : sample.nutrientRate .host 1 0 = 0 ∧ sample.nutrientRate .host 1 2 = -4 := by
  norm_num [sample, Model.nutrientRate]

example : (sample.nutrientRate .host 1 3 - sample.nutrientRate .host 1 2) * (3 - 2) ≤ 0 := by
  simpa using sample.nutrientRate_pair_le .host 1 1 (c := 2) (d := 3) (by norm_num) (by norm_num)

end MultiphaseTumourNutrientTest
