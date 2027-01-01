/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.PopulationAwarePermutation

/-!
# Tests for population-aware permutations in linear mixed models

Examples of `permute_eq`, `exists_V_eq` and `transpose_fromCols_mul_mul`: a swap of two
phenotypes, the generalized least-squares estimate and the score statistic of a permuted model,
the identity permutation, and the block form of $X^{\top} X$.
-/

open Matrix MathlibExt.Biology.StatisticalGenetics.BOLTLMM
open Domains.Biology.StatisticalGenetics.PopulationAwarePermutation

-- The permutation matrix of the transposition of two individuals swaps their phenotypes.
example (a b : ℝ) :
    (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ *ᵥ ![a, b] = ![b, a] := by
  ext i
  fin_cases i <;> simp [permMatrix_mulVec]

-- Every model has a permuted model, so the GLS estimate after a population-aware permutation of
-- the phenotypes is the GLS estimate of the original model with permuted fixed effects.
example {n p : ℕ} (M : Model n) (τ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    ∃ M' : Model n, M'.gls X (τ.permMatrix ℝ *ᵥ y) = M.gls ((τ.permMatrix ℝ)ᵀ * X) y := by
  obtain ⟨M', -, -, -, hV⟩ := exists_V_eq M τ
  exact ⟨M', (permute_eq M M' τ hV X y).2.1⟩

-- The same permuted model leaves the score statistic of every SNP unchanged.
example {n p : ℕ} (M : Model n) (τ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ)
    (x y : Fin n → ℝ) :
    ∃ M' : Model n, M'.scoreStat X x (τ.permMatrix ℝ *ᵥ y) =
      M.scoreStat ((τ.permMatrix ℝ)ᵀ * X) ((τ.permMatrix ℝ)ᵀ *ᵥ x) y := by
  obtain ⟨M', -, -, -, hV⟩ := exists_V_eq M τ
  exact ⟨M', (permute_eq M M' τ hV X y).2.2.2 x⟩

-- With the identity permutation the lemma relates a model to itself.
example {n p : ℕ} (M : Model n) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) :
    M.logLik ((1 : Equiv.Perm (Fin n)).permMatrix ℝ *ᵥ y) (X *ᵥ β) =
      M.logLik y ((((1 : Equiv.Perm (Fin n)).permMatrix ℝ)ᵀ * X) *ᵥ β) :=
  (permute_eq M M 1 (by simp) X y).1 β

-- The block form of `Xᵀ X` for `X = [Z, s]`, the case `A = I`.
example {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ) (s : Fin n → ℝ) :
    (fromCols Z (replicateCol Unit s))ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) *
        fromCols Z (replicateCol Unit s) =
      fromBlocks (Zᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Z) (replicateCol Unit (Zᵀ *ᵥ (1 *ᵥ s)))
        (replicateCol Unit (Zᵀ *ᵥ (1 *ᵥ s)))ᵀ (of fun _ _ => s ⬝ᵥ (1 *ᵥ s)) :=
  transpose_fromCols_mul_mul Z s 1 transpose_one
