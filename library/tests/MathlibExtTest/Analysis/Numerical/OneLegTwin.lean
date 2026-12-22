/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.OneLegTwin
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Focused scalar and coupled-system tests for the one-leg twin. -/

open MathlibExt.Analysis.Numerical
open LinearMultistepData
open scoped BigOperators

private theorem sum_two {E : Type*} [AddCommMonoid E] (g : Fin (1 + 1) → E) :
    (∑ j, g j) = g 0 + g 1 :=
  Fin.sum_univ_two g

private noncomputable def trapezium : LinearMultistepData 1 :=
  linearMultistepMethod 1 (by decide) ![-1, 1] ![1 / 2, 1 / 2] (by norm_num)
    (Or.inl (by norm_num))

-- The scalar one-leg twin evaluates the field at the implicit midpoint.
private theorem trapezium_iff (f : ℝ → ℝ) (h : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    trapezium.IsOneLegStep f h y n ↔
      y (n + 1) - y n = h * f ((y n + y (n + 1)) / 2) := by
  rw [trapezium, isOneLegStep_iff_coefficients]
  norm_num [sum_two, smul_eq_mul]
  have left : -y n + y (n + 1) = y (n + 1) - y n := by ring
  have right : (1 / 2 : ℝ) * y n + 1 / 2 * y (n + 1) = (y n + y (n + 1)) / 2 := by ring
  rw [left, right]

-- Scaling the coefficient lists by a negative factor gives the same step relation.
example (f : ℝ → ℝ) (h : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    (linearMultistepMethod 1 (by decide)
      (fun j => (-2 : ℝ) * (![-1, 1] : Fin 2 → ℝ) j)
      (fun j => (-2 : ℝ) * (![1 / 2, 1 / 2] : Fin 2 → ℝ) j)
      (by norm_num) (Or.inl (by norm_num))).IsOneLegStep f h y n ↔
      trapezium.IsOneLegStep f h y n := by
  unfold trapezium
  exact isOneLegStep_scale_iff (-2) _ _

private noncomputable def samples (i : ℕ) : ℝ := if i = 0 then 0 else 2

-- At states 0 and 2, squaring their midpoint gives 1, while averaging their squares gives 2.
example : trapezium.IsOneLegStep (fun x => x ^ 2) 2 samples 0 := by
  rw [trapezium_iff]
  norm_num [samples]

example : samples 1 - samples 0 ≠ (2 : ℝ) * ((samples 0 ^ 2 + samples 1 ^ 2) / 2) := by
  norm_num [samples]

-- The vector field couples the two coordinates. The step from (1,0) to (0,1)
-- at h = 2 solves the implicit midpoint equation for this rotation field.
private noncomputable def rotation (x : ℝ × ℝ) : ℝ × ℝ := (-x.2, x.1)

private noncomputable def pairSamples (i : ℕ) : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1)

example : trapezium.IsOneLegStep rotation 2 pairSamples 0 := by
  rw [trapezium, isOneLegStep_iff_coefficients]
  norm_num [sum_two, rotation, pairSamples, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]

-- A zero total right-hand weight makes normalization unavailable, not a trivial step.
example : ¬(linearMultistepMethod 1 (by decide) ![-1, 1] ![1, -1]
    (by norm_num) (Or.inl (by norm_num))).IsOneLegStep (fun _ : ℝ => 0) 1 (fun _ => 0) 0 := by
  rw [isOneLegStep_iff_coefficients]
  norm_num [sum_two]
