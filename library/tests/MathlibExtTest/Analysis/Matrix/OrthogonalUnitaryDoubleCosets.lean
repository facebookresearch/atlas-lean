/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.OrthogonalUnitaryDoubleCosets
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two-dimensional mixing and the squared-phase invariant

The mixing matrix has nonzero imaginary off-diagonal entries. Its ordinary transpose
product and that of the diagonal phase representative are different matrices with the same
characteristic polynomial. Repeating a phase with a different multiplicity gives a negative test.
-/

namespace Matrix.OrthogonalDoubleCoset.Examples

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev related {n : ℕ} (U V : M n) := ∃ L R : orthogonalGroup (Fin n) ℝ,
  U = L.val.map Complex.ofReal * V * R.val.map Complex.ofReal

private noncomputable def rot : M 2 := !![⟨3/5, 0⟩, ⟨0, 4/5⟩; ⟨0, 4/5⟩, ⟨3/5, 0⟩]
private noncomputable def phase : M 2 := diagonal ![⟨3/5, 4/5⟩, ⟨3/5, -4/5⟩]

private lemma unit_rot : rot ∈ unitaryGroup (Fin 2) ℂ := by
  apply mem_unitaryGroup_iff'.mpr; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [rot, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private lemma unit_phase : phase ∈ unitaryGroup (Fin 2) ℂ := by
  apply mem_unitaryGroup_iff'.mpr; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [phase, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, diagonal_apply,
      Matrix.one_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private lemma rot_gram : rotᵀ * rot = !![⟨-7/25, 0⟩, ⟨0, 24/25⟩; ⟨0, 24/25⟩, ⟨-7/25, 0⟩] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [rot, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, Complex.mul_re,
      Complex.mul_im, transpose_apply]

private lemma phase_gram : phaseᵀ * phase = diagonal ![⟨-7/25, 24/25⟩, ⟨-7/25, -24/25⟩] := by
  rw [phase, diagonal_transpose, diagonal_mul_diagonal]; apply congrArg diagonal
  funext i; fin_cases i <;> norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example : related rot phase ∧ rotᵀ * rot ≠ phaseᵀ * phase := by
  constructor
  · apply (factorization_and_charpoly_iff ⟨rot, unit_rot⟩ ⟨phase, unit_phase⟩).2.mpr
    change (rotᵀ * rot).charpoly = (phaseᵀ * phase).charpoly
    have tr : (rotᵀ * rot).trace = (phaseᵀ * phase).trace := by
      rw [rot_gram, phase_gram]; norm_num [trace, diag_apply, Fin.sum_univ_two, Complex.ext_iff]
    have det : (rotᵀ * rot).det = (phaseᵀ * phase).det := by
      rw [rot_gram, phase_gram, det_fin_two, det_fin_two]
      norm_num [diagonal_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
    rw [charpoly_fin_two, charpoly_fin_two (phaseᵀ * phase), tr, det]
  · intro e; have h := congrArg (fun T : M 2 ↦ (T 0 1).im) e
    rw [rot_gram, phase_gram] at h; norm_num [diagonal_apply] at h

private def a : Fin 3 → ℂ := ![1, 1, Complex.I]
private def b : Fin 3 → ℂ := ![1, Complex.I, Complex.I]

private lemma unit_phases (f : Fin 3 → ℂ) (h : ∀ i, f i = 1 ∨ f i = Complex.I) :
    diagonal f ∈ unitaryGroup (Fin 3) ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  change (diagonal f)ᴴ * diagonal f = 1
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_eq_one]; funext i
  change (starRingEnd ℂ) (f i) * f i = 1
  rcases h i with h | h <;> rw [h] <;> norm_num

private lemma neg_case : ¬related (diagonal a) (diagonal b) := by
  have ua := unit_phases a (by intro i; fin_cases i <;> simp [a])
  have ub := unit_phases b (by intro i; fin_cases i <;> simp [b])
  intro h; have e := (factorization_and_charpoly_iff ⟨_, ua⟩ ⟨_, ub⟩).2.mp h
  change ((diagonal a)ᵀ * diagonal a).charpoly = ((diagonal b)ᵀ * diagonal b).charpoly at e
  simp only [diagonal_transpose, diagonal_mul_diagonal, charpoly_diagonal] at e
  have v := congrArg (Polynomial.eval (2 : ℂ)) e
  norm_num [Fin.prod_univ_succ, a, b, Polynomial.eval_mul] at v

example : (∀ i, ‖a i * a i‖ = ‖b i * b i‖) ∧ ¬related (diagonal a) (diagonal b) := by
  refine ⟨?_, neg_case⟩; intro i; fin_cases i <;> norm_num [a, b]

end Matrix.OrthogonalDoubleCoset.Examples
