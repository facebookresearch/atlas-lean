/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.NodalErrorRange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FinCases

open MathlibExt.Analysis.Integration MathlibExt.Analysis.ODE.FiniteElement1D MeasureTheory Set Real

-- Jiří Lebl, Basic Analysis I, v6.3, §5.3, Exercise 5.3.5, p. 205: integration by parts
-- for continuously differentiable functions on the closed interval, with one-sided endpoints.
example {a b : ℝ} {f g df dg : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivWithinAt f (df x) (uIcc a b) x)
    (hg : ∀ x ∈ uIcc a b, HasDerivWithinAt g (dg x) (uIcc a b) x)
    (hdf : ContinuousOn df (uIcc a b)) (hdg : ContinuousOn dg (uIcc a b)) :
    ∫ x in a..b, f x * dg x = f b * g b - f a * g a - ∫ x in a..b, df x * g x :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hf hg
    hdf.intervalIntegrable hdg.intervalIntegrable

private noncomputable abbrev grid : Partition (0 : ℝ) 1 where
  n := 2
  points := ![0, 1 / 4, 1]
  ordered := by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> norm_num
  first := rfl
  last := rfl

-- A constant profile realizes zero error at zero cost by the defining integral formulas.
example : 0 ∈ nodalErrorRange grid (fun _ => 2) 0 := by
  exact ⟨fun _ _ => 2, fun _ => ⟨contDiff_const, rfl, rfl⟩, by simp, by simp⟩

private def data : Fin 3 → ℝ := ![0, 1, 1]

private lemma grid_mesh : grid.mesh = 3 / 4 := by
  apply le_antisymm
  · unfold Partition.mesh
    rw [dite_eq_right (show grid.n ≠ 0 by decide)]
    apply Finset.sup'_le; intro i _; change Fin 2 at i; fin_cases i <;> norm_num [grid]
  · have hw := grid.le_mesh (1 : Fin 2)
    convert hw using 1; norm_num [grid]

private lemma error_range (B : ℝ) : nodalErrorRange grid data B =
    Icc 0 (((3 / 4) / π) ^ 2 * (B - 4)) := by
  rw [nodalErrorRange_eq_Icc, grid_mesh]
  congr 3
  change (∑ i : Fin 2, (data i.succ - data i.castSucc) ^ 2 / width grid i) = 4
  rw [Fin.sum_univ_two]; norm_num [data, width, grid]

-- The slope on the short cell costs four units of energy; none is needed on the long cell.
example : nodalErrorRange grid data 3 = ∅ ∧ nodalErrorRange grid data 4 = {0} := by
  rw [error_range, error_range]; constructor
  · apply Icc_eq_empty_of_lt
    apply mul_neg_of_pos_of_neg (sq_pos_of_pos (div_pos (by norm_num) pi_pos))
    norm_num
  · simp

-- Nine is attained by spending the spare energy on the longer cell; no larger error is possible.
example : nodalErrorRange grid data (4 + 16 * π ^ 2) = Icc 0 9 := by
  rw [error_range]; congr 1; field_simp; ring
