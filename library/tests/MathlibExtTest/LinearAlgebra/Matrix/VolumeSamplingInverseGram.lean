/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.VolumeSamplingInverseGram
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Oversampled inverse Gram matrices with full and incomplete support -/

open Matrix

namespace VolumeGramTests

private abbrev G {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n)) :=
  (A.submatrix (fun k : S ↦ (k : Fin n)) id)ᵀ * A.submatrix (fun k : S ↦ (k : Fin n)) id

private lemma entry {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n)) (i j) :
    G A S i j = ∑ k ∈ S, A k i * A k j := by
  change (∑ k : S, A k.val i * A k.val j) = _
  exact Finset.sum_attach S (fun k ↦ A k i * A k j)

private noncomputable abbrev mean {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (s : ℕ) :=
  (∑ S ∈ Finset.univ.powersetCard s, (G A S).det)⁻¹ •
    ∑ S ∈ Finset.univ.powersetCard s, (G A S).det • (G A S)⁻¹

-- A zero row rules out general position at size 1, but every size-2 sample has full rank.
-- The mean is (3/2) times the full inverse Gram matrix: 3/4, not 1 / 2.
example : let A : Matrix (Fin 3) (Fin 1) ℝ := !![1; 1; 0]
    mean A 2 = (3 / 4 : ℝ) • 1 := by
  intro A
  let L : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]
  have la : L * A = 1 := by
    ext i j; fin_cases i; fin_cases j; norm_num [L, A, Matrix.mul_apply, Fin.sum_univ_three]
  have rankA : A.rank = 1 := le_antisymm (rank_le_width _) (by
    have h := rank_mul_le_right L A; rwa [la, rank_one, Fintype.card_fin] at h)
  have inv : (Aᵀ * A)⁻¹ = (1 / 2 : ℝ) • 1 := by
    apply inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; norm_num [A, Matrix.mul_apply, Fin.sum_univ_three]
  have sets : Finset.univ.powersetCard 2 = ({ {0, 1}, {0, 2}, {1, 2} } : Finset (Finset (Fin 3))) :=
    by decide
  have support (S) (hS : S ∈ Finset.univ.powersetCard 2) : 0 < (G A S).det := by
    rw [sets] at hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl <;> norm_num [det_fin_one, entry, A, Finset.sum_insert]
  have eq := (volume_sampling_inverse_gram_le A rankA (s := 2) (by decide) (by decide)).2.2 support
  change mean A 2 = _ at eq; rw [eq, inv, smul_smul]; norm_num

-- Three repeated e₁ rows and a single e₂ row. Dropping e₂ leaves a singular size-3 sample.
-- The gap is positive on e₂ but vanishes on e₁; it is not positive definite.
example : let A : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 1, 0; 1, 0; 0, 1]
    mean A 3 = diagonal ![1 / 2, 1] ∧
      (3 / 2 : ℝ) • (Aᵀ * A)⁻¹ - mean A 3 = diagonal ![0, 1 / 2] := by
  intro A
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 0]
  let V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]
  have sets : Finset.univ.powersetCard 3 =
      ({ {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3} } : Finset (Finset (Fin 4))) := by decide
  have vals : G A {0, 1, 2} = E ∧ G A {0, 1, 3} = D ∧ G A {0, 2, 3} = D ∧ G A {1, 2, 3} = D := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [entry, A, D, E, diagonal, Finset.sum_insert]
  obtain ⟨a, b, c, e⟩ := vals
  have dd : D.det = 2 := by norm_num [D, det_fin_two, diagonal]
  have ee : E.det = 0 := by norm_num [E, det_fin_two, diagonal]
  have inv : D⁻¹ = V := by
    apply inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [D, V, diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  have avg : mean A 3 = V := by
    unfold mean; rw [sets]; simp [Finset.sum_insert, a, b, c, e, dd, ee, inv,
      show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [V, diagonal]
  have fullInv : (Aᵀ * A)⁻¹ = diagonal ![1 / 3, 1] := by
    apply inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, diagonal, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, Fin.sum_univ_four]
  refine ⟨avg, ?_⟩; rw [avg, fullInv]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [V, diagonal]

end VolumeGramTests
