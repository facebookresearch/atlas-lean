/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants
open scoped Matrix

namespace MathlibExtTest.Analysis.ODE.TimeVaryingVariationOfConstants

private def A (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, t; 0, 0]

private noncomputable def X (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, t ^ 2 / 2; 0, 1]

private def B (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![0; t]

private def u (_ : ℝ) : Fin 1 → ℝ := ![1]

private noncomputable def y (t : ℝ) : Fin 2 → ℝ :=
  ![(t ^ 4 + 10 * t ^ 2 - 3) / 8, (t ^ 2 + 5) / 2]

private theorem hA : Continuous A := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [A] <;> fun_prop

private theorem hB : Continuous B := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [B] <;> fun_prop

private theorem hX (t : ℝ) : HasDerivAt X (A t * X t) t := by
  have ht : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1 <;> simp [Pi.pow_apply]
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · simpa [X, A, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const t (1 : ℝ)
  · simpa [X, A, Matrix.mul_apply, Fin.sum_univ_two] using ht
  · simpa [X, A, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const t (0 : ℝ)
  · simpa [X, A, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const t (1 : ℝ)

private theorem hXdet (t : ℝ) : IsUnit (X t).det := by
  simp [X, Matrix.det_fin_two]

private theorem hy (t : ℝ) :
    HasDerivAt y ((A t).mulVec (y t) + (B t).mulVec (u t)) t := by
  have h₁ := ((((hasDerivAt_id t).pow 4).add (((hasDerivAt_id t).pow 2).const_mul 10)).sub_const
    3).div_const 8
  have h₂ := (((hasDerivAt_id t).pow 2).add_const 5).div_const 2
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simp only [y, A, B, u]
    convert h₁ using 1 <;> simp
    ring
  · simp only [y, A, B, u]
    convert h₂ using 1 <;> simp

private theorem solution_eq : y = variationOfConstants X B u 1 ![1, 3] := by
  have hy₀ : y 1 = ![1, 3] := by
    funext i
    fin_cases i <;> norm_num [y]
  exact (variationOfConstants_isSolution hA hB (by unfold u; exact continuous_const)
    hX hXdet 1 ![1, 3]).2.2 y hy₀ hy

-- The initial time is not the normalization time of X. Check both orientations.
example : variationOfConstants X B u 1 ![1, 3] 0 = ![-(3 / 8), 5 / 2] := by
  rw [← solution_eq]
  funext i
  fin_cases i <;> norm_num [y]

example : variationOfConstants X B u 1 ![1, 3] 2 = ![53 / 8, 9 / 2] := by
  rw [← solution_eq]
  funext i
  fin_cases i <;> norm_num [y]

-- Use the specified, unnormalized matrix on both sides of the initial time, at the endpoints.
example : variationOfConstants X B u 1 ![1, 3] 0 = ![-(3 / 8), 5 / 2] ∧
    variationOfConstants X B u 1 ![1, 3] 2 = ![53 / 8, 9 / 2] := by
  have h₀ : (1 : ℝ) ∈ Set.Icc 0 2 := by norm_num
  have hu : Continuous u := continuous_const
  have hy₀ : y 1 = ![1, 3] := by
    funext i
    fin_cases i <;> norm_num [y]
  have hXi (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 2) :
      HasDerivWithinAt X (A t * X t) (Set.Icc 0 2) t :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j =>
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hX t) i) j).hasDerivWithinAt
  have hsol := variationOfConstants_isSolution_on_Icc h₀ hA.continuousOn hB.continuousOn
    hu.continuousOn hXi (fun t _ => hXdet t) ![1, 3]
  have h := hsol.2.2 y hy₀ (fun t _ => (hy t).hasDerivWithinAt)
  constructor
  · rw [← h (show (0 : ℝ) ∈ Set.Icc 0 2 by norm_num)]
    funext i
    fin_cases i <;> norm_num [y]
  · rw [← h (show (2 : ℝ) ∈ Set.Icc 0 2 by norm_num)]
    funext i
    fin_cases i <;> norm_num [y]

end MathlibExtTest.Analysis.ODE.TimeVaryingVariationOfConstants
