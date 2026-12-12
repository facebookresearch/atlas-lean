/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.MutationCatalogueFit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Regression checks for mutation-catalogue fits -/

namespace DomainsTest.Biology.CancerGenomics.MutationCatalogueFit

open Domains.Biology.CancerGenomics.MutationCatalogueFit Cslib.MachineLearning.NMF

local notation "SBS96" => Fin 6 × Fin 4 × Fin 4

private def hit : SBS96 := (0, 0, 0)
private def other : SBS96 := (0, 0, 1)

private def spot {α : Type} [Zero α] (x : α) : Matrix SBS96 (Fin 1) α :=
  Matrix.of fun i _ => if i = hit then x else 0

private def counts := spot (6 : ℕ)
private def weights := spot (2 : ℝ)
private def exposures : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 3

example : Fintype.card SBS96 = 96 := by
  norm_num [Fintype.card_prod]

-- One signature contributes 2 × 3 at the occupied context, and zero at a different 3′ base.
example : (weights * exposures) hit 0 = 6 := by
  norm_num [Matrix.mul_apply, Fin.sum_univ_one, weights, spot, exposures]

example : (weights * exposures) other 0 = 0 := by
  have h : other ≠ hit := by decide
  simp [Matrix.mul_apply, weights, spot, exposures, h]

private theorem exactReconstruction : counts.map (fun x => (x : ℝ)) = weights * exposures := by
  ext i m
  by_cases h : i = hit <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_one, counts, weights, spot, exposures, h]

private theorem weightsNonneg (i : SBS96) (j : Fin 1) : 0 ≤ weights i j := by
  by_cases h : i = hit <;> norm_num [weights, spot, h]

private theorem exposuresNonneg (j m : Fin 1) : 0 ≤ exposures j m := by
  norm_num [exposures]

-- The fit has zero loss: all independently computed residual entries are zero.
private theorem exactLoss : objective (counts.map (fun x => (x : ℝ))) weights exposures = 0 := by
  have h : counts.map (fun x => (x : ℝ)) = weights * exposures + 0 := by
    simpa only [add_zero] using exactReconstruction
  rw [objective_eq_sum_residual_sq h]
  simp

-- Client: the computed catalogue is an optimal fit, without requiring weights to sum to one.
example : IsMutationCatalogueFit counts weights exposures 0 :=
  IsMutationCatalogueFit.of_exact_reconstruction weightsNonneg exposuresNonneg exactReconstruction

-- With zero data and zero exposures the reconstruction is exact, but a weight is negative.
example : ¬ IsMutationCatalogueFit (0 : Matrix SBS96 (Fin 1) ℕ) (-weights) 0 0 := by
  intro h
  have hneg := (isMutationCatalogueFit_iff.mp h).1 hit 0
  norm_num [weights, spot] at hneg

-- With zero data and zero weights the reconstruction is exact, but an exposure is negative.
example : ¬ IsMutationCatalogueFit (0 : Matrix SBS96 (Fin 1) ℕ)
    (0 : Matrix SBS96 (Fin 1) ℝ) (-exposures) 0 := by
  intro h
  have hneg := (isMutationCatalogueFit_iff.mp h).2.1 0 0
  norm_num [exposures] at hneg

-- Reconstructing zero leaves just one nonzero residual, so this candidate has loss 6² = 36.
private theorem zeroWeightsLoss :
    objective (counts.map (fun x => (x : ℝ))) (0 : Matrix SBS96 (Fin 1) ℝ) exposures = 36 := by
  have h : counts.map (fun x => (x : ℝ)) = (0 : Matrix SBS96 (Fin 1) ℝ) * exposures + spot 6 := by
    ext i m
    by_cases hi : i = hit <;> simp [counts, spot, hi]
  rw [objective_eq_sum_residual_sq h]
  simp only [Fin.sum_univ_one, spot, Matrix.of_apply]
  rw [Finset.sum_eq_single hit]
  · norm_num
  · intro i _ hi
    simp [hi]
  · simp

-- The nonnegative zero-weight candidate is feasible with the right residual but not optimal.
example : ¬ IsMutationCatalogueFit counts (0 : Matrix SBS96 (Fin 1) ℝ) exposures (spot 6) := by
  intro h
  have hmin := (isMutationCatalogueFit_iff.mp h).2.2.2 weights exposures weightsNonneg exposuresNonneg
  rw [zeroWeightsLoss, exactLoss] at hmin
  norm_num at hmin

-- A pair that is optimal cannot be declared a fit with the wrong residual.
example : ¬ IsMutationCatalogueFit counts weights exposures (spot 1) := by
  intro h
  have hentry := (isMutationCatalogueFit_iff.mp h).2.2.1 hit 0
  norm_num [counts, weights, spot, exposures, Fin.sum_univ_one] at hentry

-- Rank zero is not an exact fit on these counts: the empty sum leaves the full residual.
example : ∃ (W : Matrix SBS96 (Fin 0) ℝ) (H : Matrix (Fin 0) (Fin 1) ℝ),
    IsMutationCatalogueFit counts W H (spot 6) := by
  obtain ⟨W, H, U, h⟩ := exists_mutationCatalogueFit counts 0
  have hU : U = spot 6 := by
    ext i m
    have hentry := (isMutationCatalogueFit_iff.mp h).2.2.1 i m
    by_cases hi : i = hit <;> simpa [counts, spot, hi] using hentry.symm
  exact ⟨W, H, hU ▸ h⟩

-- No samples: the objective sums over an empty set and the residual has no entries.
example : IsMutationCatalogueFit (0 : Matrix SBS96 (Fin 0) ℕ)
    (0 : Matrix SBS96 (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ) 0 := by
  refine isMutationCatalogueFit_iff.mpr ⟨fun _ _ => by simp, fun _ j => j.elim0,
    fun _ j => j.elim0, fun W H _ _ => ?_⟩
  rw [objective_eq_sum_residual_sq (U := (0 : Matrix SBS96 (Fin 0) ℝ)) (Matrix.ext fun _ j => j.elim0)]
  simpa using objective_nonneg ((0 : Matrix SBS96 (Fin 0) ℕ).map (fun x => (x : ℝ))) W H

end DomainsTest.Biology.CancerGenomics.MutationCatalogueFit
