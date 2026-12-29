/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.NetworkedPartialCorrelation

/-! # Tests for the networked partial correlation -/

open Matrix SimpleGraph
open MathlibExt.Probability.Statistics.NetworkedPartialCorrelation

-- The paths from a vertex to itself contribute only the one-vertex path, of weight `σ_xx`; on the
-- complete graph on three variables the decomposition of `σ_11` is that single term.
example (S : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ p : (⊤ : SimpleGraph (Fin 3)).Path 1 1, pathWeight S p.1 = S 1 1 :=
  sum_pathWeight_self S ⊤ 1

-- For a positive definite `Σ` with no other variable (`R` empty), the partial covariance is the
-- covariance `σ_xy`, and so is the networked partial covariance.
example (S : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ) (hS : S.PosDef) :
    partialCovariance S = S (.inl 0) (.inl 1) ∧
      networkedPartialCovariance S = S (.inl 0) (.inl 1) := by
  have hσ : partialCovariance S = S (.inl 0) (.inl 1) := by
    simp [partialCovariance]
    rfl
  refine ⟨hσ, ?_⟩
  rw [← hσ]
  exact (networkedPartialCovariance_eq_of_toBlocks₁₂_eq_zero hS
    (by ext i j; exact j.elim0)).2

-- The identity on three variables: its first two variables are not adjacent in its concentration
-- graph.
example : ¬ (concentrationGraph (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)).Adj
    (.inl 0) (.inl 1) := by
  simp [concentrationGraph, fromRel_adj]

-- So the networked partial covariance of the identity vanishes.
example : networkedPartialCovariance (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) = 0 :=
  (networkedPartialCovariance_eq_zero_iff PosDef.one).2 (by simp [concentrationGraph, fromRel_adj])

-- The principal minor on all variables, for a `2 × 2` positive definite `Σ`:
-- `|Σ_VV| = |K_∅∅| / |K| = 1 / |K|`.
example (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosDef) :
    (S.submatrix ((↑) : ↥(Finset.univ : Finset (Fin 2)) → Fin 2) (↑)).det = 1 / S⁻¹.det := by
  rw [det_submatrix_eq_det_inv_compl_div hS]
  congr 1
  have : IsEmpty ↥(Finset.univ : Finset (Fin 2))ᶜ := ⟨fun i => by simpa using i.2⟩
  exact det_isEmpty

-- For a positive definite `Σ` with no other variable, the vector correlation is `0`, and the
-- networked partial correlation is the partial correlation.
example (S : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ) (hS : S.PosDef) :
    vectorCorrelation S = 0 ∧ networkedPartialCorrelation S =
      MathlibExt.Probability.Statistics.GaussianGraphicalModel.partialCorrelation S := by
  have h0 := (networkedPartialCovariance_eq_of_toBlocks₁₂_eq_zero hS
    (by ext i j; exact j.elim0)).1
  refine ⟨h0, ?_⟩
  rw [networkedPartialCorrelation_eq hS, h0]
  simp
