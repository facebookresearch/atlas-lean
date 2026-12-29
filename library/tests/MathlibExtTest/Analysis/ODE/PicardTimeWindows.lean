/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.PicardTimeWindows
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set ODE
open scoped NNReal

-- Recover Lebl's exercise and apply the Picard certificate, rather than inserting an
-- explicit exponential solution. The initial time and value are both arbitrary.
example (t y₀ h : ℝ) (hh : 0 < h) (hs : h < 1 / 2) :
    ∃ R M K : ℝ≥0, 0 < M ∧ h ≤ R ∧ h * ((M : ℝ) + K * R) ≤ R ∧
      ∃ f : ℝ → ℝ, f t = y₀ ∧ ∀ s ∈ Icc (t - h) (t + h),
        HasDerivWithinAt f (f s) (Icc (t - h) (t + h)) s := by
  obtain ⟨R, M, K, hM, hR, hsize, H⟩ := (exists_picard_rectangle_affine_iff
    (a := 1) one_ne_zero 0 t y₀ hh).mpr (Or.inl (by rw [abs_one, mul_one]; linarith))
  obtain ⟨f, hf, hdf⟩ := H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨R, M, K, hM, hR, hsize, f, hf, fun s hs => by simpa using hdf s hs⟩

-- At the critical time for y' = -2y + 6, a rectangle works precisely at the equilibrium 3.
example (y : ℝ) :
    (∃ R M K : ℝ≥0, 0 < M ∧ (1 / 4 : ℝ) ≤ R ∧ (1 / 4 : ℝ) * ((M : ℝ) + K * R) ≤ R ∧
      IsPicardLindelof (fun _ z : ℝ => -2 * z + 6)
        (⟨0, by norm_num [mem_Icc]⟩ : Icc (0 - 1 / 4 : ℝ) (0 + 1 / 4)) y R 0 M K) ↔ y = 3 := by
  rw [exists_picard_rectangle_affine_iff (by norm_num : (-2 : ℝ) ≠ 0) 6 0 y
    (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num
  constructor <;> intro h <;> linarith

-- A constant zero solution exists globally, but the stricter rectangle estimate still fails
-- above the half-width threshold, even for zero initial value.
example : ¬ ∃ R M K : ℝ≥0, 0 < M ∧ (1 : ℝ) ≤ R ∧ (1 : ℝ) * ((M : ℝ) + K * R) ≤ R ∧
    IsPicardLindelof (fun _ z : ℝ => 1 * z + 0)
      (⟨5, by norm_num [mem_Icc]⟩ : Icc (5 - 1 : ℝ) (5 + 1)) 0 R 0 M K := by
  rw [exists_picard_rectangle_affine_iff one_ne_zero 0 5 0 (by norm_num : (0 : ℝ) < 1)]
  norm_num
