/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.ProbabilityCurrent
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for spatial probability currents

A variable diffusion coefficient contributes to the current even for a constant scalar
field. A planar rotation changes the current but not its divergence.
-/

namespace DomainsTest.Biology.SystemsBiology.ProbabilityCurrent

open Domains.Biology.SystemsBiology.ProbabilityCurrent MathlibExt.Probability.FokkerPlanck Matrix

-- At x = 2 with p = 3, D(x) = x and no force, the score vanishes but the current is -3.
example : probabilityCurrent 0 (fun x => !![x 0]) (fun _ => 3) ![2] 0 = -3 := by
  have hD : DifferentiableAt ℝ (fun x : Fin 1 → ℝ => x 0) ![2] :=
    (hasFDerivAt_apply 0 _).differentiableAt
  rw [probabilityCurrent_eq_smul_velocity _ (differentiableAt_const _) (by norm_num)
    (by intro i j; fin_cases i; fin_cases j; exact hD)]
  have hg : grad (fun _ : Fin 1 → ℝ => Real.log 3) ![2] = 0 := by
    ext i
    simp [grad, pderiv]
  simp [divergence, hg, pderiv, (hasFDerivAt_apply (𝕜 := ℝ) 0 ![(2 : ℝ)]).fderiv]

private noncomputable def turn : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private theorem turn_skew : turnᵀ = -turn := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [turn]

-- A nonzero increment at the first basis vector.
example : probabilityCurrent (fun y => turn *ᵥ y) 0 (fun _ => 1) ![1, 0] 1 = 1 := by
  simp [probabilityCurrent, divergence, pderiv, turn, mulVec, dotProduct, Fin.sum_univ_two]

-- The same increment preserves the divergence everywhere, including at the origin.
example (x : Fin 2 → ℝ) :
    divergence (probabilityCurrent (fun y => turn *ᵥ y) 0 (fun _ => 1)) x = 0 := by
  have hz : probabilityCurrent (d := 2) 0 0 (fun _ => 1) = 0 := by
    funext y i
    simp [probabilityCurrent, divergence, pderiv]
  have hJ : DifferentiableAt ℝ (probabilityCurrent 0 0 (fun _ => 1)) x := by
    rw [hz]
    exact differentiableAt_const _
  have h := divergence_probabilityCurrent_add_rotation turn_skew hJ (differentiableAt_const _)
    (c := 0) (by ext i; simp [grad, pderiv])
  rw [zero_add, hz] at h
  exact h.trans (by simp [divergence, pderiv])

end DomainsTest.Biology.SystemsBiology.ProbabilityCurrent
