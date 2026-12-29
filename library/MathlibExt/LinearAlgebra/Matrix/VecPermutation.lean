/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Data.Matrix.PEquiv

/-!
# Vec-permutation matrix

The vec-permutation matrix sends the column-stacked vector of a rectangular real matrix to
that of its transpose. Its transpose is both its left and its right inverse.
-/

@[expose] public section

namespace WantedExt.Biology.VecPermutationWanted

open Matrix
open scoped BigOperators Kronecker

/-- **Vec-permutation matrix.** The vec-permutation matrix `K = ∑_{i,j} E_ij ⊗ E_ijᵀ`, with
`E_ij` the `s × ω` matrix unit.

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Eq. (4) and Box 2,
https://doi.org/10.1002/ecm.1306. -/
noncomputable def vecPerm (s ω : ℕ) : Matrix (Fin s × Fin ω) (Fin ω × Fin s) ℝ :=
  ∑ i, ∑ j, let E : Matrix (Fin s) (Fin ω) ℝ := single i j 1; E ⊗ₖ Eᵀ

private theorem vecPerm_eq_prodComm_toMatrix (s ω : ℕ) :
    vecPerm s ω = (Equiv.prodComm (Fin s) (Fin ω)).toPEquiv.toMatrix := by
  ext p q
  simp only [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  simp_rw [vecPerm, transpose_single, single_kronecker_single, one_mul,
    ← Fintype.sum_prod_type', Matrix.sum_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single p]
  · by_cases h : q = (p.2, p.1) <;> simp [Prod.swap, h, eq_comm]
  · intro r _ hr
    simp [hr]
  · simp

/-- **The vec-permutation matrix transposes and is orthogonal.** For every `s × ω` matrix `N`,
`vec Nᵀ = K vec N`, and `Kᵀ K = I` and `K Kᵀ = I`.

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Eq. (4) and Box 2, for
`vec Nᵀ = K vec N`; the orthogonality of `K` is not stated there,
https://doi.org/10.1002/ecm.1306. -/
theorem vecPerm_spec (s ω : ℕ) :
    (∀ N : Matrix (Fin s) (Fin ω) ℝ, vec Nᵀ = vecPerm s ω *ᵥ vec N) ∧
    (vecPerm s ω)ᵀ * vecPerm s ω = 1 ∧ vecPerm s ω * (vecPerm s ω)ᵀ = 1 := by
  rw [vecPerm_eq_prodComm_toMatrix, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm]
  refine ⟨fun N => ?_, ?_, ?_⟩
  · rw [PEquiv.toMatrix_toPEquiv_mulVec]
    exact vec_transpose N
  all_goals simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]

end WantedExt.Biology.VecPermutationWanted
