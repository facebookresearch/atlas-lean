/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.OrthogonalMixedModelLikelihood
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for orthogonal invariance of the linear mixed model likelihood

A two-individual model with unequal kinship entries and positive variance components exercises
both a rotation and a reflection. The tests check all matrix and variance identities and the
likelihood equality for both SNPs and arbitrary covariate coefficients and SNP effects.

Source: R. Mott, C. Fischer, P. Prins et al., "Private genomes and public SNPs: homomorphic
encryption of genotypes and phenotypes for shared quantitative genetics", Genetics (2020),
"Statistical preliminaries" and "Orthogonal transformations", Equations 1–16,
https://doi.org/10.1534/genetics.120.303153.
-/

@[expose] public section

namespace DomainsTest.Biology.OrthogonalMixedModelLikelihood

open Matrix MathlibExt.Biology.StatisticalGenetics.BOLTLMM
open WantedExt.Biology.OrthogonalMixedModelLikelihoodWanted

private def H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 1]

private noncomputable def M : Model 2 where
  K := (1 / (2 : ℝ)) • (H * Hᵀ)
  σg2 := 1
  σe2 := 3
  posSemidef_K := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_self_mul_conjTranspose H).smul (by norm_num : 0 ≤ 1 / (2 : ℝ))
  σg2_nonneg := zero_le_one
  σe2_pos := by norm_num

private noncomputable def rotation : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]

private noncomputable def reflection : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, 4 / 5; 4 / 5, -(3 / 5)]

private lemma rotation_orthogonal : rotationᵀ * rotation = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two]

private lemma reflection_orthogonal : reflectionᵀ * reflection = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflection, Matrix.mul_apply, Fin.sum_univ_two]

example : rotation.det = 1 ∧ reflection.det = -1 := by
  norm_num [rotation, reflection, Matrix.det_fin_two]

example : ∃ N : Model 2, N.K 0 0 ≠ N.K 1 1 := by
  refine ⟨M, ?_⟩
  norm_num [M, H, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, vecHead,
    vecTail, Function.swap]

example (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P = rotation ∨ P = reflection) :
    (P * H)ᵀ * (P * H) = Hᵀ * H ∧
      (1 / (2 : ℝ)) • ((P * H) * (P * H)ᵀ) = P * M.K * Pᵀ ∧
      (transformedModel M P).V = P * M.V * Pᵀ ∧
      P * M.V * Pᵀ = M.σg2 • (P * M.K * Pᵀ) + M.σe2 • 1 ∧
      (transformedModel M P).σg2 = 1 ∧ (transformedModel M P).σe2 = 3 ∧
      (transformedModel M P).σg2 /
        ((transformedModel M P).σg2 + (transformedModel M P).σe2) = 1 / 4 := by
  have ho : Pᵀ * P = 1 := hP.elim
    (fun h => h ▸ rotation_orthogonal) (fun h => h ▸ reflection_orthogonal)
  have h := logLik_orthogonal (by decide) (by decide) ![5, -2]
    (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) H P ho M (by norm_num [M]) rfl
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, rfl, rfl, by norm_num [transformedModel, M]⟩

example (α : Fin 1 → ℝ) (β : ℝ) (j : Fin 2) :
    (transformedModel M rotation).logLik (rotation *ᵥ ![5, -2])
        ((rotation * (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ)) *ᵥ α +
          β • (fun i => (rotation * H) i j)) =
      M.logLik ![5, -2] ((!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ α +
        β • (fun i => H i j)) ∧
    (transformedModel M reflection).logLik (reflection *ᵥ ![5, -2])
        ((reflection * (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ)) *ᵥ α +
          β • (fun i => (reflection * H) i j)) =
      M.logLik ![5, -2] ((!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ α +
        β • (fun i => H i j)) := by
  have hr := logLik_orthogonal (by decide) (by decide) ![5, -2]
    (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) H rotation rotation_orthogonal M
    (by norm_num [M]) rfl
  have hf := logLik_orthogonal (by decide) (by decide) ![5, -2]
    (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) H reflection reflection_orthogonal M
    (by norm_num [M]) rfl
  exact ⟨hr.2.2.2.2.2 α β j, hf.2.2.2.2.2 α β j⟩

example : ![5, -2] - ((!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ ![2] +
    (1 : ℝ) • (fun i => H i 0)) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [H, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, vecHead,
    Function.comp_apply] at h0

end DomainsTest.Biology.OrthogonalMixedModelLikelihood
