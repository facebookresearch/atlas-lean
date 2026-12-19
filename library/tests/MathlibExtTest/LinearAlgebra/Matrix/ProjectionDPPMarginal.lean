/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ProjectionDPPMarginal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Joint inclusion is not the product of the singleton marginals -/

open Matrix Set.powersetCard

namespace BasisMarginalTests

private abbrev A : Matrix (Fin 5) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 1; 1, 1, 1; 1, 1, 0]
private abbrev T : Finset (Fin 5) := {0, 1}
private abbrev G : Matrix (Fin 3) (Fin 3) ℝ := !![3, 2, 1; 2, 3, 1; 1, 1, 2]
private noncomputable abbrev V : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 8 : ℝ) • !![5, -3, -1; -3, 5, -1; -1, -1, 5]

-- Of the three possible completions of the first two rows, two have weight one and
-- the third is singular. The total weight of all bases is eight.
example (j : Fin 5) : (A.submatrix ![0, 1, j] id).det ^ 2 = ![0, 0, 1, 1, 0] j := by
  rw [det_fin_three]; fin_cases j <;> norm_num [A, submatrix_apply]

example : let K := A * (Aᵀ * A)⁻¹ * Aᵀ
    let prob := (∑ s : Set.powersetCard (Fin 5) 3, if T ⊆ s.val then
      (A.submatrix (ofFinEmbEquiv.symm s) id).det ^ 2 else 0) / (Aᵀ * A).det
    prob = 1 / 4 ∧ K 0 0 * K 1 1 = 25 / 64 ∧ (Aᵀ * A).det = 8 := by
  intro K prob
  have basis : A.submatrix (![0, 1, 2] : Fin 3 → Fin 5) id = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have rankA : A.rank = 3 := le_antisymm (rank_le_width A) (by
    have h := rank_submatrix_le A (![0, 1, 2] : Fin 3 → Fin 5) id
    rwa [basis, rank_one, Fintype.card_fin] at h)
  have gram : Aᵀ * A = G := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, G, Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ]
  have inv : (Aᵀ * A)⁻¹ = V := by
    rw [gram]; apply inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [G, V, Matrix.mul_apply, Fin.sum_univ_three]
  let f : Fin 2 → T := ![⟨0, by decide⟩, ⟨1, by decide⟩]
  let e := Equiv.ofBijective f (by decide : Function.Bijective f)
  let M := K.submatrix (fun i : T ↦ (i : Fin 5)) (fun i : T ↦ (i : Fin 5))
  have kdef : K = A * V * Aᵀ := by change A * (Aᵀ * A)⁻¹ * Aᵀ = _; rw [inv]
  have corner : M.submatrix e e = !![5 / 8, -3 / 8; -3 / 8, 5 / 8] := by
    dsimp only [M]; rw [kdef]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [e, f, V, A, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three,
        submatrix_apply, vecMul, dotProduct, vecHead, vecTail, Function.swap]
  have marginal := volume_basis_inclusion_eq_det_projection A rankA T
  change prob = M.det at marginal
  refine ⟨?_, ?_, ?_⟩
  · rw [marginal, ← det_submatrix_equiv_self e M, corner]; norm_num [det_fin_two]
  · have h₀ := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 0) corner
    have h₁ := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 1 1) corner
    change K 0 0 = 5 / 8 at h₀; change K 1 1 = 5 / 8 at h₁; rw [h₀, h₁]; norm_num
  · rw [gram]; norm_num [G, det_fin_three]

end BasisMarginalTests
