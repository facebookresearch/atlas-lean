/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SingularValueStochasticBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the stochastic bounds on squared entries -/

open Matrix

namespace StochExamples

-- A nonreal shear has positive least singular value but an asymmetric zero pattern.
private def shear : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]

private lemma shear_min_pos : 0 < shear.toEuclideanLin.singularValues 1 := by
  apply (shear.toEuclideanLin.injective_iff_forall_lt_finrank_singularValues_pos.mp ?_) 1
    (by simp)
  have hdet : IsUnit shear.det := by norm_num [shear, Matrix.det_fin_two]
  intro x y hxy
  have h : shear *ᵥ (⇑x) = shear *ᵥ (⇑y) := by
    exact congrArg WithLp.ofLp hxy
  have h' := Matrix.mulVec_injective_of_isUnit (shear.isUnit_iff_isUnit_det.mpr hdet) h
  exact PiLp.ext fun i ↦ congrFun h' i

-- No single doubly stochastic matrix can satisfy both bounds on this shear.
private lemma shear_no_common : ¬ ∃ P ∈ doublyStochastic ℝ (Fin 2), ∀ i j,
    shear.toEuclideanLin.singularValues 1 ^ 2 * P i j ≤ ‖shear i j‖ ^ 2 ∧
      ‖shear i j‖ ^ 2 ≤ shear.toEuclideanLin.singularValues 0 ^ 2 * P i j := by
  rintro ⟨P, hP, h⟩
  have h10 := (h 1 0).1
  have h01 := (h 0 1).2
  norm_num [shear] at h10 h01
  have hz : P 1 0 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h10 (sq_pos_of_pos shear_min_pos))
    (nonneg_of_mem_doublyStochastic hP)
  have hr := sum_row_of_mem_doublyStochastic hP 0
  have hc := sum_col_of_mem_doublyStochastic hP 0
  rw [Fin.sum_univ_two] at hr hc
  have hzero : P 0 1 = 0 := by linarith
  rw [hzero, mul_zero] at h01
  linarith

-- For a scalar 3+4i, the squared singular value is 25, not the complex square.
private noncomputable def phase : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ 3 + 4 * Complex.I

private lemma phase_sq : phase.toEuclideanLin.singularValues 0 ^ 2 = 25 := by
  have hh := phase.toEuclideanLin.hasEigenvalue_adjoint_comp_self_sq_singularValues
    (n := 0) (by simp)
  obtain ⟨x, hx⟩ := hh.exists_hasEigenvector
  have he := hx.apply_eq_smul
  have hx0 : x 0 ≠ 0 := by
    intro h
    apply hx.2
    ext i
    fin_cases i
    exact h
  have hgram : phaseᴴ * phase = (25 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [phase, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    ring_nf
    norm_num [Complex.I_sq]
  have h := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) he
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
  change (phaseᴴ *ᵥ (phase *ᵥ ⇑x)) 0 = _ at h
  rw [Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  change (25 : ℂ) * x 0 = _ * x 0 at h
  apply Complex.ofReal_injective
  push_cast
  exact (mul_right_cancel₀ hx0 h).symm

-- The actual witnesses guaranteed by the theorem on this shear must be different.
example : ∃ P ∈ doublyStochastic ℝ (Fin 2), ∃ Q ∈ doublyStochastic ℝ (Fin 2), P ≠ Q ∧
    ∀ i j, shear.toEuclideanLin.singularValues 1 ^ 2 * P i j ≤ ‖shear i j‖ ^ 2 ∧
      ‖shear i j‖ ^ 2 ≤ shear.toEuclideanLin.singularValues 0 ^ 2 * Q i j := by
  obtain ⟨P, hP, Q, hQ, h⟩ := Matrix.exists_doublyStochastic_singularValues_entry_bounds
    (by norm_num : 0 < 2) shear
  exact ⟨P, hP, Q, hQ, fun he ↦ shear_no_common ⟨P, hP, he ▸ h⟩, h⟩

-- Even when both singular values are zero, the witnesses must still have unit margins.
example : ∃ P ∈ doublyStochastic ℝ (Fin 2), ∃ Q ∈ doublyStochastic ℝ (Fin 2),
    ∀ i j, (0 : ℝ) * P i j ≤ 0 ∧ 0 ≤ 0 * Q i j := by
  simpa using Matrix.exists_doublyStochastic_singularValues_entry_bounds (by norm_num : 0 < 2)
    (0 : Matrix (Fin 2) (Fin 2) ℂ)

-- In order one both bounds are equalities.
example : ∃ P ∈ doublyStochastic ℝ (Fin 1), ∃ Q ∈ doublyStochastic ℝ (Fin 1),
    ∀ i j, 25 * P i j ≤ ‖phase i j‖ ^ 2 ∧ ‖phase i j‖ ^ 2 ≤ 25 * Q i j := by
  simpa only [Nat.sub_self, phase_sq] using
    Matrix.exists_doublyStochastic_singularValues_entry_bounds (by norm_num : 0 < 1) phase

-- All margins of this capacity matrix are at least one, but the first two rows can use only
-- column zero. The lower bound really requires rectangle cuts, not just individual margins.
private def bottleneck : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 0, 0; 0, 1, 1]

example : (∀ i, 1 ≤ ∑ j, bottleneck i j) ∧ (∀ j, 1 ≤ ∑ i, bottleneck i j) ∧
    ¬ ∃ P ∈ doublyStochastic ℝ (Fin 3), ∀ i j, P i j ≤ bottleneck i j := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [bottleneck, Fin.sum_univ_three]
  · intro j; fin_cases j <;> norm_num [bottleneck, Fin.sum_univ_three]
  · rintro ⟨P, hP, h⟩
    have low (i j : Fin 3) := nonneg_of_mem_doublyStochastic hP (i := i) (j := j)
    have r0 := sum_row_of_mem_doublyStochastic hP 0
    have r1 := sum_row_of_mem_doublyStochastic hP 1
    have c0 := sum_col_of_mem_doublyStochastic hP 0
    simp only [Fin.sum_univ_three] at r0 r1 c0
    have hb : P 0 1 ≤ 0 ∧ P 0 2 ≤ 0 ∧ P 1 1 ≤ 0 ∧ P 1 2 ≤ 0 :=
      ⟨h 0 1, h 0 2, h 1 1, h 1 2⟩
    linarith [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, low 2 0]

end StochExamples
