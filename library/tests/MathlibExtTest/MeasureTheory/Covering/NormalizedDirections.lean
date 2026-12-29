/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Covering.NormalizedDirections
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open EuclideanSpace

-- The statement applies in every finite dimension without a noncollinearity assumption.
example {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hxd : ‖x‖ < ‖x - y‖) (hyd : ‖y‖ < ‖x - y‖) :
    1 ≤ ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ :=
  one_le_norm_sub_normalized hx hy hxd hyd

-- Unequal lengths and raw distance below one. Check the normalized distance independently.
example :
    let x : EuclideanSpace ℝ (Fin 2) := !₂[14 / 20, 0]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[5 / 20, 12 / 20]
    ‖x - y‖ < 1 ∧ 1 ≤ ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ∧
      ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 = 16 / 13 := by
  intro x y
  have hx : ‖x‖ = 14 / 20 := by
    rw [← sq_eq_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 14 / 20),
      real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [x, PiLp.toLp_apply]
  have hy : ‖y‖ = 13 / 20 := by
    rw [← sq_eq_sq₀ (norm_nonneg y) (by norm_num : (0 : ℝ) ≤ 13 / 20),
      real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [y, PiLp.toLp_apply]
  have hd : ‖x - y‖ = 15 / 20 := by
    rw [← sq_eq_sq₀ (norm_nonneg (x - y)) (by norm_num : (0 : ℝ) ≤ 15 / 20),
      real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [x, y, PiLp.toLp_apply]
  refine ⟨by norm_num [hd], one_le_norm_sub_normalized (by norm_num [hx]) (by norm_num [hy])
    (by norm_num [hx, hd]) (by norm_num [hy, hd]), ?_⟩
  rw [hx, hy, real_norm_sq_eq, Fin.sum_univ_two]
  norm_num [x, y, PiLp.toLp_apply, smul_eq_mul]

-- On one ray the shorter vector passes its distance test, yet the unit directions coincide.
example :
    let x : EuclideanSpace ℝ (Fin 1) := !₂[2]
    let y : EuclideanSpace ℝ (Fin 1) := !₂[5]
    0 < ‖x‖ ∧ 0 < ‖y‖ ∧ ‖x‖ < ‖x - y‖ ∧ ‖x - y‖ < ‖y‖ ∧
      ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ = 0 := by
  intro x y
  have line (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  norm_num [line, x, y, PiLp.toLp_apply, smul_eq_mul]

-- At the excluded boundary both lengths equal the separation and the unit chord has length one.
example :
    let x : EuclideanSpace ℝ (Fin 4) := !₂[1, 1, 1, 1]
    let y : EuclideanSpace ℝ (Fin 4) := !₂[1, 1, 1, -1]
    ‖x‖ = 2 ∧ ‖y‖ = 2 ∧ ‖x - y‖ = 2 ∧ ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ = 1 := by
  intro x y
  have two (v : EuclideanSpace ℝ (Fin 4)) :
      ‖v‖ = 2 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 2 ^ 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg v) (by norm_num : (0 : ℝ) ≤ 2),
      real_norm_sq_eq, Fin.sum_univ_four]
  have hx : ‖x‖ = 2 := (two x).mpr (by norm_num [x, PiLp.toLp_apply])
  have hy : ‖y‖ = 2 := (two y).mpr (by norm_num [y, PiLp.toLp_apply])
  have hd : ‖x - y‖ = 2 := (two (x - y)).mpr (by norm_num [x, y, PiLp.toLp_apply])
  refine ⟨hx, hy, hd, ?_⟩
  rw [hx, hy, ← smul_sub, norm_smul, hd]
  norm_num
