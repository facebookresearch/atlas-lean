/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.RKHSRegression
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two-individual tests for RKHS regression -/

open Matrix MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.RKHSRegression
open Cslib.MachineLearning.GaussianProcessRegression (kernelMatrix)
open MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel (isPosDefKernel_of_eq_inner)

local notation "sampleX" => (![![0, 1], ![2, 1]] : Fin 2 → Fin 2 → ℝ)

-- The squared distance is four but the mean squared difference is two.
example : kernelMatrix (gaussianMarkerKernel 1) sampleX sampleX =
    !![1, Real.exp (-2); Real.exp (-2), 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [kernelMatrix, gaussianMarkerKernel, Fin.sum_univ_two]

example {h : ℝ} (hh : 0 < h) :
    kernelMatrix (gaussianMarkerKernel h) sampleX sampleX 0 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hh) (by norm_num [Fin.sum_univ_two])

-- A singular Gram matrix is allowed: the two individuals share the second marker.
example :
    let k := fun a b : Fin 2 → ℝ => a 1 * b 1
    let U := multivariateGaussian 0 ((2 : ℝ) • kernelMatrix k sampleX sampleX)
    let E := multivariateGaussian 0 ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    IsRKHSRegression (U.prod E) sampleX k 5 2 3 Prod.fst Prod.snd
      (fun ω => WithLp.toLp 2 (fun _ => 5) + ω.1 + ω.2) := by
  refine ⟨inferInstance, le_rfl, by decide, ?_, ?_, by norm_num, by norm_num,
    measurable_fst, measurable_snd, indepFun_prod measurable_id measurable_id,
    by simp, by simp, fun _ => rfl⟩
  · intro i j hij
    have h := congrFun hij 0
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  · apply isPosDefKernel_of_eq_inner (fun a => a 1)
    intro a b
    simp [mul_comm]
