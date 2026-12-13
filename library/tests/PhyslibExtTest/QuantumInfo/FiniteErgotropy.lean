/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.FiniteErgotropy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open Matrix Complex Finset FiniteErgotropy
open scoped Matrix ComplexOrder

namespace FiniteErgotropyExamples

/-- A complex change of basis that produces a coherent mixed input. -/
private def u : Matrix.unitaryGroup (Fin 2) ℂ := ⟨!![3/5, (4/5)*I; (4/5)*I, 3/5], by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.star_def,
      Complex.ext_iff, Matrix.one_apply, map_ofNat]⟩

/-- Eigenvalues of the mixed qubit state, sorted largest first. -/
private def r : Fin 2 → ℝ := ![3/4, 1/4]

/-- Signed energy levels in increasing order. -/
private def e : Fin 2 → ℝ := ![-1, 2]

/-- The mixed state with populations three quarters and one quarter in the complex frame. -/
private def qubit : MState (Fin 2) :=
  (MState.ofClassical (ProbDistribution.mk' r (by intro i; fin_cases i <;> norm_num [r])
    (by norm_num [r, Fin.sum_univ_two]))).uConj u

private lemma basis_state : inFrame u r = qubit.M := rfl

private lemma matrix_of_frame {n : ℕ} (V : Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (f : Fin (n+1) → ℝ) : (inFrame V f).mat =
      V.val * Matrix.diagonal (fun k ↦ (f k : ℂ)) * V.valᴴ := rfl

private lemma id_frame {n : ℕ} (f : Fin (n+1) → ℝ) :
    (inFrame 1 f).mat = Matrix.diagonal (fun k ↦ (f k : ℂ)) := by rw [matrix_of_frame]; simp

private lemma actual_energy : energy (inFrame 1 e) qubit = 71/100 := by
  rw [energy, MState.exp_val, real_inner_comm, HermitianMat.inner_eq_re_trace, ←basis_state]
  change ((inFrame 1 e).mat * (inFrame u r).mat).trace.re = _
  rw [id_frame, matrix_of_frame]
  change ((Matrix.diagonal _ * (u.val * Matrix.diagonal _ * u.valᴴ) :
    Matrix (Fin 2) (Fin 2) ℂ)).trace.re = _
  norm_num [u, e, r, Matrix.trace, Matrix.vecMul, dotProduct, Matrix.mul_apply,
    Matrix.diagonal_apply, Complex.star_def,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat, Complex.mul_re, Complex.mul_im]

-- The state has a genuinely imaginary coherence, not just a complex type of entries.
example : qubit.m 0 1 = -(6/25 : ℂ)*I := by
  have hs (f : Fin (1+1) → ℝ) : ∑ k, f k = f 0+f 1 := Fin.sum_univ_two f
  change qubit.M.mat 0 1 = _; rw [←basis_state, matrix_of_frame]
  norm_num [u, r, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def, map_ofNat, Complex.ext_iff, hs]

-- Actual starting energy 71/100, minimum −1/4, maximum extracted work 24/25. Coherence is
-- nonreal, so replacing the state by its computational diagonal changes the problem.
example : IsGreatest (Set.range (extractedWork (inFrame 1 e) qubit)) (24/25) ∧
    extractedWork (inFrame 1 e) qubit (star u) = 24/25 := by
  have hr : Antitone r := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [r] at *
  have he : Monotone e := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [e] at *
  obtain ⟨hm,_,ha⟩ := ordered_alignment (inFrame 1 e) qubit u 1 r e hr he basis_state rfl
  have hp : (∑ i : Fin 2, e i * r i) = -(1/4 : ℝ) := by norm_num [Fin.sum_univ_two, e, r]
  rw [actual_energy, hp] at hm ha; norm_num at hm ha; exact ⟨hm,ha⟩

-- The only prefix misses 8/25 of the maximal population. Its gap has size three.
example : prefixDeficit (1 : Matrix.unitaryGroup (Fin 2) ℂ) r qubit 0 = 8/25 := by
  rw [prefixDeficit, HermitianMat.inner_eq_re_trace, ←basis_state]
  change (∑ i : Fin 2, (if i.val ≤ 0 then (1:ℝ) else 0) * r i) -
    ((inFrame 1 (fun i : Fin 2 ↦ if i.val ≤ 0 then 1 else 0)).mat * (inFrame u r).mat).trace.re = _
  rw [id_frame, matrix_of_frame]
  norm_num [Fin.sum_univ_two, u, r, Matrix.trace, Matrix.vecMul, dotProduct, Matrix.mul_apply,
    Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, Complex.star_def, map_ofNat, Complex.mul_re, Complex.mul_im]

/-- Ground-state population in the second coordinate of a degenerate ground space. -/
private def ground := MState.pure (Ket.basis (1 : Fin 3))

/-- Interchange the two tied ground coordinates. -/
private def swap : Matrix.unitaryGroup (Fin 3) ℂ := ⟨!![0,1,0; 1,0,0; 0,0,1], by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.one_apply]⟩

-- A passive state can fail saturation at a zero gap. The two-dimensional ground block,
-- not its arbitrary first basis vector, is what the positive gap tests.
example : let r₃ : Fin 3 → ℝ := ![1,0,0]; let e₃ : Fin 3 → ℝ := ![0,0,2]
    ergotropy (inFrame 1 e₃) ground = 0 ∧ prefixDeficit 1 r₃ ground 0 = 1 ∧
    prefixDeficit 1 r₃ ground 1 = 0 := by
  intro r₃ e₃
  have hR : inFrame swap r₃ = ground.M := by
    have hs (f : Fin (2+1) → ℂ) : ∑ k, f k = f 0+f 1+f 2 := Fin.sum_univ_three f
    ext1; rw [matrix_of_frame]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [inFrame, HermitianMat.conj_apply_mat, HermitianMat.diagonal, swap, r₃,
        ground, MState.pure, Ket.basis, Ket.apply, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.vecMulVec, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Complex.star_def, hs]
  have h₀ : prefixDeficit 1 r₃ ground 0 = 1 := by
    rw [prefixDeficit, HermitianMat.inner_eq_re_trace]
    change (∑ i : Fin 3, _) -
      (((inFrame 1 _).mat * ground.m : Matrix (Fin 3) (Fin 3) ℂ)).trace.re = _
    rw [id_frame]
    norm_num [r₃, ground, MState.m,
      MState.pure, Ket.basis, Ket.apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.vecMulVec, Matrix.diagonal_apply]
  have h₁ : prefixDeficit 1 r₃ ground 1 = 0 := by
    rw [prefixDeficit, HermitianMat.inner_eq_re_trace]
    change (∑ i : Fin 3, _) -
      (((inFrame 1 _).mat * ground.m : Matrix (Fin 3) (Fin 3) ℂ)).trace.re = _
    rw [id_frame]
    norm_num [r₃, ground, MState.m,
      MState.pure, Ket.basis, Ket.apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.vecMulVec, Matrix.diagonal_apply]
  refine ⟨?_,h₀,h₁⟩
  have hd : Antitone r₃ := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [r₃] at *
  have hu : Monotone e₃ := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [e₃] at *
  apply (passivity_iff _ _ swap 1 r₃ e₃ hd hu hR rfl).2.mpr
  intro k h; fin_cases k
  · norm_num [e₃] at h
  · exact h₁

end FiniteErgotropyExamples
