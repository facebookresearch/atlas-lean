/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for compact-SVD Newton–Schulz convergence

Concrete examples cover positive singular values below and above one, tall and wide matrices,
a matrix of deficient rank, and rank zero. The scalar tests distinguish the two possible
limiting signs exhibited beyond the sufficient positive interval.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix
section PolarNewtonSchulz

open _root_.Matrix Filter Set
open scoped Topology

private lemma half_mem_basin : (1 / 2 : ℝ) ∈ Ioo 0 (Real.sqrt 3) := by
  constructor
  · norm_num
  · exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr (by norm_num)

private lemma three_halves_mem_basin : (3 / 2 : ℝ) ∈ Ioo 0 (Real.sqrt 3) := by
  constructor
  · norm_num
  · exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr (by norm_num)

theorem diagonal_convergence :
    Tendsto (fun k : ℕ => (polarNewtonSchulz^[k])
      (!![1 / 2, 0; 0, 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ)) atTop
      (𝓝 (!![1 / 2, 0; 0, 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ).polarFactor) := by
  apply tendsto_polarNewtonSchulz_iterate_of_compact_svd _ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 3 / 2]
  · simp
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]
  · intro i
    fin_cases i
    · exact half_mem_basin
    · exact three_halves_mem_basin

theorem tall_convergence :
    Tendsto (fun k : ℕ => (polarNewtonSchulz^[k])
      (!![3 / 10; 2 / 5] : Matrix (Fin 2) (Fin 1) ℝ)) atTop
      (𝓝 (!![3 / 10; 2 / 5] : Matrix (Fin 2) (Fin 1) ℝ).polarFactor) := by
  apply tendsto_polarNewtonSchulz_iterate_of_compact_svd _
    (!![3 / 5; 4 / 5] : Matrix (Fin 2) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1 / 2)
  · ext i j
    fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp
  · ext i j
    fin_cases j; fin_cases i <;>
      norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  · intro _
    exact half_mem_basin

theorem wide_convergence :
    Tendsto (fun k : ℕ => (polarNewtonSchulz^[k])
      (!![9 / 10, 6 / 5] : Matrix (Fin 1) (Fin 2) ℝ)) atTop
      (𝓝 (!![9 / 10, 6 / 5] : Matrix (Fin 1) (Fin 2) ℝ).polarFactor) := by
  apply tendsto_polarNewtonSchulz_iterate_of_compact_svd _
    (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (!![3 / 5; 4 / 5] : Matrix (Fin 2) (Fin 1) ℝ) (fun _ => 3 / 2)
  · simp
  · ext i j
    fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i; fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  · intro _
    exact three_halves_mem_basin

theorem rank_deficient_convergence :
    Tendsto (fun k : ℕ => (polarNewtonSchulz^[k])
      (!![0, 3 / 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) atTop
      (𝓝 (!![0, 3 / 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).polarFactor) := by
  apply tendsto_polarNewtonSchulz_iterate_of_compact_svd _
    (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)
    (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) (fun _ => 3 / 2)
  · ext i j
    fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  · intro _
    exact three_halves_mem_basin

theorem rank_zero_convergence :
    Tendsto (fun k : ℕ => (polarNewtonSchulz^[k])
      (0 : Matrix (Fin 2) (Fin 3) ℝ)) atTop
      (𝓝 (0 : Matrix (Fin 2) (Fin 3) ℝ).polarFactor) := by
  apply tendsto_polarNewtonSchulz_iterate_of_compact_svd _
    (0 : Matrix (Fin 2) (Fin 0) ℝ) (0 : Matrix (Fin 3) (Fin 0) ℝ) (fun i => Fin.elim0 i)
  · ext i
    exact Fin.elim0 i
  · ext i
    exact Fin.elim0 i
  · simp
  · intro i
    exact Fin.elim0 i

-- The witness stays at one after the second update.
example : ∃ x : ℝ, Real.sqrt 3 < x ∧ ∀ k : ℕ, (polarNewtonSchulzScalar^[k + 2]) x = 1 := by
  obtain ⟨x, hx, _, _, hx₂⟩ := polarNewtonSchulzScalar_outside_basin.1
  refine ⟨x, hx, fun k => ?_⟩
  rw [Function.iterate_add_apply, hx₂]
  exact Function.iterate_fixed polarNewtonSchulzScalar_one k

-- The positive rational starting point lies outside the interval and cannot converge to one.
example : Real.sqrt 3 < 9 / 5 ∧
    ¬ Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (9 / 5)) atTop (𝓝 (1 : ℝ)) := by
  refine ⟨(Real.sqrt_lt' (by norm_num)).mpr (by norm_num), fun h => ?_⟩
  have := tendsto_nhds_unique polarNewtonSchulzScalar_outside_basin.2 h
  norm_num at this

end PolarNewtonSchulz
end MathlibExtTest.LinearAlgebra.Matrix
