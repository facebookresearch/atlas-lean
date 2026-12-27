/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MixedPowerNormEquality
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f : Fin 2 → Fin 2 → ℝ) (hf : ∀ i j, 0 < f i j) :=
  (mixed_power_norm_equality (fun _ => 1/2) (fun _ => 1/2) f (by norm_num) (by norm_num)
    hf (1/2) 2 (by norm_num) (by norm_num)).2

-- Explicit cases at the subunit exponent p = 1/2 with q = 1, weights w = (1,1) and the
-- unnormalised weights v = (1,2).
private noncomputable def wt : Fin 2 → ℝ := fun _ => 1
private noncomputable def vt : Fin 2 → ℝ := ![1, 2]
-- Proportional columns: rows (1,4) and (4,16).
private noncomputable def fp : Fin 2 → Fin 2 → ℝ := ![![1, 4], ![4, 16]]
-- Nonproportional columns: rows (1,4) and (4,1).
private noncomputable def fn : Fin 2 → Fin 2 → ℝ := ![![1, 4], ![4, 1]]

private theorem sqrt_four : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_sixteen : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
  rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_twenty : (20 : ℝ) ^ (1 / 2 : ℝ) = 2 * (5 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
    ← Real.sqrt_eq_rpow (2 ^ 2), Real.sqrt_sq (by norm_num)]

private theorem sq_sqrt_five : ((5 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 5 := by
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]

-- Proportional columns: equality, with L = R = 125.
example :
    (∑ i, wt i * (∑ j, vt j * fp i j ^ (1 / 2 : ℝ)) ^ ((1 : ℝ) / (1 / 2))) ^ (1 / (1 : ℝ)) = 125 ∧
    (∑ j, vt j * ((∑ i, wt i * fp i j ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) ^ (1 / 2 : ℝ)) ^
      (1 / (1 / 2 : ℝ)) = 125 := by
  have H := mixed_power_norm_equality wt vt fp (fun _ => by norm_num [wt])
    (fun j => by fin_cases j <;> norm_num [vt]) (fun i j => by fin_cases i <;> fin_cases j <;>
      norm_num [fp]) (1 / 2) 1 (by norm_num) (by norm_num)
  have e : (∑ i, wt i * (∑ j, vt j * fp i j ^ (1 / 2 : ℝ)) ^ ((1 : ℝ) / (1 / 2))) ^ (1 / (1 : ℝ))
      = 125 := by
    norm_num [wt, vt, fp, Fin.sum_univ_two, sqrt_four, sqrt_sixteen]
  refine ⟨e, ?_⟩
  rw [← e]; symm
  refine H.2.mpr ?_
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [wt, fp, Fin.sum_univ_two]

-- Nonproportional columns: strict inequality, with L = 41 < R = 45.
example :
    (∑ i, wt i * (∑ j, vt j * fn i j ^ (1 / 2 : ℝ)) ^ ((1 : ℝ) / (1 / 2))) ^ (1 / (1 : ℝ)) = 41 ∧
    (∑ j, vt j * ((∑ i, wt i * fn i j ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) ^ (1 / 2 : ℝ)) ^
      (1 / (1 / 2 : ℝ)) = 45 ∧
    (∑ i, wt i * (∑ j, vt j * fn i j ^ (1 / 2 : ℝ)) ^ ((1 : ℝ) / (1 / 2))) ^ (1 / (1 : ℝ)) <
    (∑ j, vt j * ((∑ i, wt i * fn i j ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) ^ (1 / 2 : ℝ)) ^
      (1 / (1 / 2 : ℝ)) := by
  have H := mixed_power_norm_equality wt vt fn (fun _ => by norm_num [wt])
    (fun j => by fin_cases j <;> norm_num [vt]) (fun i j => by fin_cases i <;> fin_cases j <;>
      norm_num [fn]) (1 / 2) 1 (by norm_num) (by norm_num)
  have notProp : ¬ ∀ i j k : Fin 2, fn i j / (∑ i, wt i * fn i j ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) =
      fn i k / (∑ i, wt i * fn i k ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) := by
    intro h; have := h 0 0 1; norm_num [wt, fn, Fin.sum_univ_two] at this
  refine ⟨?_, ?_, lt_of_le_of_ne H.1 (fun e => notProp (H.2.mp e))⟩
  · norm_num [wt, vt, fn, Fin.sum_univ_two, sqrt_four]
  · norm_num [wt, vt, fn, Fin.sum_univ_two]
    nlinarith [sq_sqrt_five]
