/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FixedIdempotentCommutator
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for fixed-idempotent commutators

The rectangular example distinguishes compatible and incompatible roots for the same
nonzero row and column. A separate Jordan block example rules out every idempotent
with the prescribed commutator, not just one candidate.
-/

namespace FixedComm.Examples

open Matrix Matrix.FixedIdempotent

noncomputable section

section Rectangular

private def B : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]
private def C : Matrix (Fin 2) (Fin 1) ℂ := !![2; 0]
private def S : Matrix (Fin 1) (Fin 1) ℂ := !![3 / 2]
private def T : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![3 / 2, 1 / 2]
private def T' : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-3 / 2, 1 / 2]

private def P := fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (0 : Matrix (Fin 2) (Fin 2) ℂ)
private def candidate (U : Matrix (Fin 2) (Fin 2) ℂ) :=
  fromBlocks ((1 / 2 : ℂ) • 1 + S) B (-C) ((1 / 2 : ℂ) • 1 - U)

example : B ≠ 0 ∧ C ≠ 0 := by
  constructor
  · intro h
    have he := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℂ ↦ M 0 0) h
    norm_num [B] at he
  · intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℂ ↦ M 0 0) h
    norm_num [C] at he

example : S * S = !![9 / 4] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [S, Matrix.mul_apply]

private theorem compatible :
    S * S = B * C + (1 / 4 : ℂ) • 1 ∧ T * T = C * B + (1 / 4 : ℂ) • 1 ∧
      S * B = B * T ∧ T * C = C * S := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [B, C, S, T, Matrix.mul_apply, Matrix.one_apply, diagonal_apply, Fin.sum_univ_two]

example : candidate T * candidate T = candidate T ∧
    P * candidate T - candidate T * P = fromBlocks 0 B C 0 := by
  obtain ⟨hS, hT, hB, hC⟩ := compatible
  exact blockWitness_spec B C S T hS hT hB hC

-- All nine entries, in the order hub, first coordinate, second coordinate.
private theorem candidate_entries :
    candidate T = fromBlocks !![2] !![1, 0] !![-2; 0] !![-1, 0; 0, 0] := by
  rw [candidate, fromBlocks_inj]
  refine ⟨?_, rfl, ?_, ?_⟩ <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> norm_num [S, C, T, Matrix.one_apply, diagonal_apply]

-- Check idempotency independently by multiplying the displayed entries.
example : candidate T * candidate T = candidate T := by
  rw [candidate_entries, fromBlocks_multiply, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : P * candidate T - candidate T * P = fromBlocks 0 B C 0 := by
  simp [P, candidate, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

example : ∃ Q, Q * Q = Q ∧ P * Q - Q * P = fromBlocks 0 B C 0 :=
  (exists_commutator_iff B C).2 ⟨S, T, compatible⟩

-- Reversing the sign on the coupled coordinate leaves both square equations intact.
example : S * S = B * C + (1 / 4 : ℂ) • 1 ∧ T' * T' = C * B + (1 / 4 : ℂ) • 1 := by
  refine ⟨compatible.1, ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, C, T', diagonal_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]

example : S * B ≠ B * T' ∧ T' * C ≠ C * S := by
  constructor
  · intro h
    have he := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℂ ↦ M 0 0) h
    norm_num [S, B, T', diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two] at he
  · intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℂ ↦ M 0 0) h
    norm_num [S, C, T', diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two] at he

-- Squaring changes the hub-to-first-coordinate entry from 1 to 4.
example : candidate T' * candidate T' ≠ candidate T' := by
  intro h
  rw [candidate, fromBlocks_multiply, fromBlocks_inj] at h
  have he := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℂ ↦ M 0 0) h.2.1
  norm_num [S, B, T', Matrix.one_apply, diagonal_apply, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, Fin.sum_univ_two] at he

end Rectangular

section Jordan

private def jordan : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

private theorem jordan_no_square_root : ¬ ∃ G : Matrix (Fin 2) (Fin 2) ℂ, G * G = jordan := by
  rintro ⟨G, hG⟩
  have hcomm : G * jordan = jordan * G := by rw [← hG, mul_assoc]
  -- Commutation forces an upper triangular root with equal diagonal entries.
  have h10 : G 1 0 = 0 := by
    simpa [jordan, Matrix.mul_apply, Fin.sum_univ_two] using
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hcomm.symm)
  have hdiag : G 0 0 = G 1 1 := by
    simpa [jordan, Matrix.mul_apply, Fin.sum_univ_two] using
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hcomm)
  have hsquare : G 0 0 * G 0 0 = 0 := by
    simpa [jordan, Matrix.mul_apply, Fin.sum_univ_two, h10] using
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hG)
  have h00 := mul_self_eq_zero.mp hsquare
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hG
  simp [jordan, Matrix.mul_apply, Fin.sum_univ_two, ← hdiag, h00] at h01

-- For B = I and C = J - I/4, the criterion would require a square root of J.
private theorem jordan_no_idempotent :
    let I := (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let P := fromBlocks I 0 0 (0 : Matrix (Fin 2) (Fin 2) ℂ)
    let C := jordan - (1 / 4 : ℂ) • I
    ¬ ∃ Q, Q * Q = Q ∧ P * Q - Q * P = fromBlocks 0 I C 0 := by
  dsimp only
  intro h
  obtain ⟨G, _, hG, _⟩ := (exists_commutator_iff 1 (jordan - (1 / 4 : ℂ) • 1)).1 h
  exact jordan_no_square_root ⟨G, by simpa using hG⟩

end Jordan

end

end FixedComm.Examples
