/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PolarNewtonSchulzNormalized
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-! # The rank-one endpoint for Frobenius normalization -/

open Matrix Filter Set
open scoped Topology Matrix.Norms.Frobenius

-- The only singular value of this column is 5, so normalization attains the closed endpoint.
example :
    let G : Matrix (Fin 2) (Fin 1) ℝ := !![3; 4]
    let X := ‖G‖⁻¹ • G
    5 / ‖G‖ = 1 ∧ 5 / ‖G‖ ∈ Ioc 0 1 ∧ X.polarFactor = G.polarFactor ∧
      Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) X) atTop (𝓝 G.polarFactor) := by
  intro G X
  have hn : ‖G‖ = 5 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    norm_num [G, Fin.sum_univ_succ, Real.rpow_two]
  have hG : G ≠ 0 := norm_pos_iff.mp (by rw [hn]; norm_num)
  let U : Matrix (Fin 2) (Fin 1) ℝ := !![3 / 5; 4 / 5]
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i; fin_cases j; norm_num [U, Matrix.mul_apply, Fin.sum_univ_succ]
  have hd : G = U * diagonal (fun _ => (5 : ℝ)) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ := by
    ext i j
    fin_cases j; fin_cases i <;> norm_num [G, U, Matrix.mul_diagonal]
  obtain ⟨hb, hp, ht⟩ := polarNewtonSchulz_normalized G hG U 1 (fun _ => 5) hU
    (by simp) hd (by intro; norm_num)
  exact ⟨by rw [hn]; norm_num, hb 0, hp, ht⟩
