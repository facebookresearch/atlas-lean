/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic

/-!
# A permutation in the support of a doubly stochastic matrix

The support form of Birkhoff's theorem, in a low-level module so that matrix results can use it
without importing rental harmony or Kakutani's theorem. The declaration keeps its original name,
under the rental harmony namespace, so that its name and graph link are unchanged; the rental
harmony module re-exports it.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.RentalHarmony

open Finset

variable {ι : Type*} [Fintype ι]

/-- A real square matrix with nonnegative entries whose rows and columns all sum to `1` has a
permutation `σ` with every entry `M i (σ i)` positive. This is the support form of Birkhoff's
theorem. -/
theorem exists_perm_pos_of_doublyStochastic (M : ι → ι → ℝ) (hnn : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j = 1) (hcol : ∀ j, ∑ i, M i j = 1) :
    ∃ σ : Equiv.Perm ι, ∀ i, 0 < M i (σ i) := by
  classical
  have hds : Matrix.of M ∈ doublyStochastic ℝ ι :=
    (mem_doublyStochastic_iff_sum).2 ⟨hnn, hrow, hcol⟩
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hds
  obtain ⟨σ, hσ⟩ : ∃ σ, 0 < w σ := by
    by_contra h
    push Not at h
    have : ∑ σ, w σ ≤ 0 := Finset.sum_nonpos fun σ _ => h σ
    linarith
  refine ⟨σ, fun i => ?_⟩
  have hentry : M i (σ i) =
      ∑ τ : Equiv.Perm ι, w τ * (if σ i ∈ τ.toPEquiv i then (1 : ℝ) else 0) := by
    have := congrArg (fun A : Matrix ι ι ℝ => A i (σ i)) hwM
    simp only [Matrix.sum_apply, Matrix.smul_apply, PEquiv.toMatrix_apply, smul_eq_mul,
      Matrix.of_apply] at this
    exact this.symm
  rw [hentry]
  have hterm : ∀ τ ∈ (univ : Finset (Equiv.Perm ι)),
      0 ≤ w τ * (if σ i ∈ τ.toPEquiv i then (1 : ℝ) else 0) := by
    intro τ _
    split_ifs
    · simpa using hw0 τ
    · simp
  have hle := Finset.single_le_sum hterm (Finset.mem_univ σ)
  have hσσ : (w σ * (if σ i ∈ σ.toPEquiv i then (1 : ℝ) else 0)) = w σ := by
    simp [Equiv.toPEquiv_apply]
  linarith

end MathlibExt.GameTheory.FairDivision.RentalHarmony
