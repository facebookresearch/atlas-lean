/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CentrosymmetricEmbeddability

/-!
# Tests for the embeddability of strand-symmetric Markov matrices

The parameters of a concrete strand-symmetric matrix, the matrix `S`, a rate matrix built from
two blocks and a block pair that gives none, and the set of non-identifiable matrices.
-/

namespace DomainsTest.Biology.Phylogenetics.CentrosymmetricEmbeddability

open Matrix ProbabilityTheory WantedExt.Biology.StrandSymmetricIdentifiabilityWanted
open Domains.Biology.Phylogenetics.CentrosymmetricEmbeddability

/-- The parameters of the matrix whose first two rows are `(1/2, 1/4, 1/8, 1/8)` and
`(1/8, 3/8, 1/4, 1/4)`. -/
private noncomputable def p₁ : Fin 6 → ℝ := ![1 / 2, 1 / 4, 1 / 8, 1 / 8, 3 / 8, 1 / 4]

example : StrandSymmetric (csMatrix p₁) := strandSymmetric_csMatrix p₁

example : csMatrix p₁ 0 3 = 1 / 8 ∧ csMatrix p₁ 1 3 = 1 / 4 ∧ csMatrix p₁ 3 0 = 1 / 8 := by
  norm_num [csMatrix, p₁]

/-- Its parameters: `λ = 5/8`, `μ = 5/8`, `α = 1/8`, `α' = -1/8`, `β = 3/8`, `β' = 1/8`,
`Δ = 0` and `λ₁ = 1/4`. -/
example : lam (csMatrix p₁) = 5 / 8 ∧ mu (csMatrix p₁) = 5 / 8 ∧ alpha (csMatrix p₁) = 1 / 8 ∧
    alpha' (csMatrix p₁) = -1 / 8 ∧ beta (csMatrix p₁) = 3 / 8 ∧ beta' (csMatrix p₁) = 1 / 8 ∧
    disc (csMatrix p₁) = 0 ∧ eig₁ (csMatrix p₁) = 1 / 4 := by
  norm_num [lam, mu, alpha, alpha', beta, beta', disc, eig₁, csMatrix, p₁]

example : S⁻¹ 0 0 = 1 / 2 ∧ S⁻¹ 3 3 = -1 / 2 := by
  rw [S_inv]
  norm_num [S]

/-- The blocks `[[-1, 1], [1, -1]]` and `[[-2, 1/2], [-1/2, -3]]` give a rate matrix. -/
example : IsRateMatrix (S * diagBlocks !![-1, -(-1); -(-1), -1] !![-2, 1 / 2; -1 / 2, -3] * S⁻¹) :=
  (isRateMatrix_S_mul_diagBlocks_iff (-1) (-1) (-2) (1 / 2) (-1 / 2) (-3)).mpr
    ⟨by norm_num [abs_of_neg], by norm_num [abs_of_pos], by norm_num, by norm_num⟩

/-- With the lower block's diagonal entry `δ = 0` above `β₁ = -1`, the matrix is not a rate
matrix. -/
example : ¬ IsRateMatrix (S * diagBlocks !![-1, -(-1); -(-1), -1] !![0, 0; 0, -2] * S⁻¹) := by
  rw [isRateMatrix_S_mul_diagBlocks_iff]
  norm_num

/-- The set of strand-symmetric Markov matrices with two distinct generators is nonempty. -/
example : ∃ p : Fin 6 → ℝ, ∃ Q₁ Q₂ : Matrix (Fin 4) (Fin 4) ℝ, Q₁ ≠ Q₂ ∧ IsRateMatrix Q₁ ∧
    IsRateMatrix Q₂ ∧ NormedSpace.exp Q₁ = csMatrix p ∧ NormedSpace.exp Q₂ = csMatrix p := by
  obtain ⟨U, -, hU, hUp⟩ := embeddability_criterion.2.2
  obtain ⟨p, hp⟩ := MeasureTheory.nonempty_of_measure_ne_zero hU.ne'
  exact ⟨p, (hUp p hp).2.2.1⟩

end DomainsTest.Biology.Phylogenetics.CentrosymmetricEmbeddability
