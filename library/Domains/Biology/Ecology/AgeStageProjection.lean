/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.VecPermutation

/-!
# Age-by-stage projection

In each entry, the stage transition and fertility rates come from the initial age `b`.
The age advancement and offspring assignment matrices depend on the resulting stage `i`.
-/

@[expose] public section

namespace WantedExt.Biology.VecPermutationWanted

open Matrix
open scoped BigOperators Kronecker

/-- The **age-by-stage projection matrix** `Ã = Kᵀ 𝔻 K 𝕌 + Kᵀ ℍ K 𝔽`, where `K` is the
vec-permutation matrix and `𝕌 = ∑_j E_jj ⊗ U_j`, `𝔽 = ∑_j E_jj ⊗ F_j`, `𝔻 = ∑_i E_ii ⊗ D_i`
and `ℍ = ∑_i E_ii ⊗ H_i` are the block-diagonal matrices of the age-specific stage transitions
`U_j`, the age-specific fertilities `F_j`, the stage-specific age advancement `D_i` and the
stage-specific offspring age assignment `H_i`.

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Eqs. (1)–(4), (10)–(13) and Box 2,
https://doi.org/10.1002/ecm.1306. -/
noncomputable def ageStageProjection (s ω : ℕ)
    (U F : Fin ω → Matrix (Fin s) (Fin s) ℝ)
    (D H : Fin s → Matrix (Fin ω) (Fin ω) ℝ) :
    Matrix (Fin ω × Fin s) (Fin ω × Fin s) ℝ :=
  let K := vecPerm s ω
  let Ubar : Matrix (Fin ω × Fin s) (Fin ω × Fin s) ℝ :=
    ∑ j, (single j j 1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ U j
  let Fbar : Matrix (Fin ω × Fin s) (Fin ω × Fin s) ℝ :=
    ∑ j, (single j j 1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ F j
  let Dbar : Matrix (Fin s × Fin ω) (Fin s × Fin ω) ℝ :=
    ∑ i, (single i i 1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ D i
  let Hbar : Matrix (Fin s × Fin ω) (Fin s × Fin ω) ℝ :=
    ∑ i, (single i i 1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ H i
  Kᵀ * Dbar * K * Ubar + Kᵀ * Hbar * K * Fbar

theorem ageStageProjection_apply (s ω : ℕ)
    (U F : Fin ω → Matrix (Fin s) (Fin s) ℝ)
    (D H : Fin s → Matrix (Fin ω) (Fin ω) ℝ) (a b : Fin ω) (i k : Fin s) :
    ageStageProjection s ω U F D H (a, i) (b, k) =
      D i a b * U b i k + H i a b * F b i k := by
  -- Transposing a matrix unit identifies the corresponding column of K.
  have hcol (c : Fin ω) (l : Fin s) : (vecPerm s ω).col (c, l) = Pi.single (l, c) 1 := by
    simpa only [transpose_single, vec_single, mulVec_single_one] using
      ((vecPerm_spec s ω).1 (single l c 1)).symm
  have hconj (A : Matrix (Fin s × Fin ω) (Fin s × Fin ω) ℝ) (c : Fin ω) (l : Fin s) :
      ((vecPerm s ω)ᵀ * A * vecPerm s ω) (a, i) (c, l) = A (i, a) (l, c) := by
    change ((vecPerm s ω)ᵀ * A) (a, i) ⬝ᵥ (vecPerm s ω).col (c, l) = _
    rw [hcol, dotProduct_single_one]
    change (vecPerm s ω).col (a, i) ⬝ᵥ A.col (l, c) = _
    rw [hcol, single_one_dotProduct, col_apply]
  -- The two block diagonals force the intermediate index to be (b, i).
  simp only [ageStageProjection, Matrix.add_apply]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp [Fintype.sum_prod_type, hconj, Matrix.sum_apply, single_apply, ite_and, ite_mul, mul_ite]

end WantedExt.Biology.VecPermutationWanted
