/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RealSchurHorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests of prescribed real diagonals under orthogonal similarity -/

open Matrix Finset

private abbrev x : Fin 3 → ℕ := ![0, 6, 0]
private abbrev d : Fin 3 → ℕ := ![1, 3, 2]

-- Unsorted target and repeated eigenvalues. The rank-one input has only one nonzero
-- diagonal entry; all three entries of the output must be nonzero. Check the actual
-- required squared row coordinates of a *single* orthogonal matrix.
example : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q ∈ orthogonalGroup (Fin 3) ℝ ∧
    ∀ j, Q 1 j ^ 2 = (d j : ℝ) / 6 := by
  have total : ∑ i, d i = ∑ i, x i := by decide
  have sub : ∀ s : Finset (Fin 3), ∃ t : Finset (Fin 3), t.card = s.card ∧
      ∑ i ∈ s, d i ≤ ∑ i ∈ t, x i := by decide
  obtain ⟨Q, hQ, hh⟩ := exists_orthogonal_diagonal_of_majorization
    (fun i ↦ (x i : ℝ)) (fun i ↦ (d i : ℝ)) (by exact_mod_cast total) (by
      intro s; obtain ⟨t, ht, h⟩ := sub s; exact ⟨t, ht, by exact_mod_cast h⟩)
  refine ⟨Q, hQ, fun j ↦ ?_⟩
  have h := hh j
  rw [Matrix.mul_assoc] at h
  simp [Matrix.mul_apply, Fin.sum_univ_three, x] at h
  nlinarith

-- For an arbitrary real symmetric input, interpolate between two orderings of the
-- eigenvalues. The output need not be an eigendiagonal, even though its total is the trace.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (σ : Equiv.Perm ι) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Q : Matrix ι ι ℝ, Q ∈ orthogonalGroup ι ℝ ∧ ∀ i,
      (Qᵀ * A * Q) i i = (1 - t) * hA.eigenvalues i + t * hA.eigenvalues (σ i) := by
  let l := hA.eigenvalues
  let y := fun i ↦ (1 - t) * l i + t * l (σ i)
  have se (s : Finset ι) : ∑ i ∈ s, y i =
      (1 - t) * ∑ i ∈ s, l i + t * ∑ i ∈ s.map σ.toEmbedding, l i := by
    simp [y, sum_add_distrib, mul_sum]
  apply hA.exists_orthogonal_conj_diagonal_of_majorization y
  · rw [se, Finset.map_univ_equiv]; dsimp [l]; ring
  · intro s
    rcases le_total (∑ i ∈ s, l i) (∑ i ∈ s.map σ.toEmbedding, l i) with h | h
    · refine ⟨s.map σ.toEmbedding, card_map _, ?_⟩
      rw [se]; change _ ≤ ∑ i ∈ s.map σ.toEmbedding, l i
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
    · refine ⟨s, rfl, ?_⟩
      rw [se]; change _ ≤ ∑ i ∈ s, l i
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h)]

-- Empty order is allowed and requires no division by the dimension.
example (x d : Fin 0 → ℝ) : ∃ Q : Matrix (Fin 0) (Fin 0) ℝ,
    Q ∈ orthogonalGroup (Fin 0) ℝ ∧ ∀ i, (Qᵀ * diagonal x * Q) i i = d i := by
  apply exists_orthogonal_diagonal_of_majorization x d (by simp)
  intro s; exact ⟨s, rfl, sum_le_sum (fun i _ ↦ Fin.elim0 i)⟩
