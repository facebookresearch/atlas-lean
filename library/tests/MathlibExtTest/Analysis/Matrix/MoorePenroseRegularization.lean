/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Matrix.MoorePenroseRegularization

open Filter
open scoped Topology Matrix

namespace MathlibExtTest.Analysis.Matrix.MoorePenroseRegularization

-- A nonzero rectangular matrix of deficient rank: both limits are its transpose.
private def A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0]

example : Tendsto (fun ε : ℝ ↦ (Aᵀ * A + ε • 1)⁻¹ * Aᵀ) (𝓝[>] 0) (𝓝 Aᵀ) ∧
    Tendsto (fun ε : ℝ ↦ Aᵀ * (A * Aᵀ + ε • 1)⁻¹) (𝓝[>] 0) (𝓝 Aᵀ) := by
  have h : Matrix.IsMoorePenroseInverse A Aᵀ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;> rfl
  simpa only [← h.eq_moorePenrose] using A.tendsto_regularized_gram_inverses_moorePenrose

-- For an invertible matrix the limit is the ordinary inverse.
example {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (h : IsUnit M) :
    Tendsto (fun ε : ℝ ↦ (Mᵀ * M + ε • 1)⁻¹ * Mᵀ) (𝓝[>] 0) (𝓝 M⁻¹) := by
  simpa only [Matrix.moorePenrose_eq_inv_of_isUnit h] using
    M.tendsto_regularized_gram_inverses_moorePenrose.1

end MathlibExtTest.Analysis.Matrix.MoorePenroseRegularization
