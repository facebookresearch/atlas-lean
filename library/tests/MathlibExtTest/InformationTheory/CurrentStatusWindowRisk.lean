/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CurrentStatusWindowRisk
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped BigOperators ENNReal

example :
    let U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let P := Measure.pi fun _ : Fin 64 => U.prod U
    let E := {z : ℝ × ℝ | z.2 ∈ Ioc (1 / 2 : ℝ) (5 / 8) ∧ z.1 ≤ z.2}
    let T := fun x : Fin 64 → ℝ × ℝ =>
      (∑ i, (8 : ℝ) * E.indicator (1 : ℝ × ℝ → ℝ) (x i)) / 64
    (∫ x, (T x - 1 / 2) ^ 2 ∂P) ≤ 3 / 16 := by
  classical
  intro U P E T
  let _ : IsProbabilityMeasure U :=
    ⟨by
      change volume.restrict (Icc (0 : ℝ) 1) univ = 1
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hdom : U ≤ (volume : Measure ℝ) + volume := by
    have hle : U ≤ (volume : Measure ℝ) := Measure.restrict_le_self
    refine hle.trans ?_
    intro s
    rw [add_apply]
    exact le_add_of_nonneg_right zero_le
  have ht := InformationTheory.current_status_window_risk (n := 64) (by decide) U hdom
  have hc : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
    calc
      _ = ((4 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by norm_num
      _ = _ := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hF : U.real (Iic (1 / 2 : ℝ)) = 1 / 2 := by
    have hs : Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 2 : ℝ) := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨hy, h0, _⟩; exact ⟨h0, hy⟩
      · rintro ⟨h0, hy⟩; exact ⟨hy, h0, by linarith⟩
    change (volume.restrict (Icc (0 : ℝ) 1)).real (Iic (1 / 2 : ℝ)) = _
    rw [measureReal_restrict_apply measurableSet_Iic, hs, Real.volume_real_Icc]
    norm_num
  dsimp only at ht
  norm_num [hc, hF] at ht
  simpa [T, E, P, U] using ht
