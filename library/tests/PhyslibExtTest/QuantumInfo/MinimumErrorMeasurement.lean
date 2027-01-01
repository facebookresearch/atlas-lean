/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.MinimumErrorMeasurement

open Matrix PhyslibExt.QuantumInfo.MinimumError
open scoped Matrix ComplexOrder

namespace PhyslibExtTest.QuantumInfo.MinimumErrorMeasurement

/-- Qubit matrices. -/
private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
/-- Computational basis projector. -/
private def D (i : Fin 2) : M := vecMulVec (Pi.single i 1) (star (Pi.single i 1))
/-- The common coherence shared by the states, before normalization. -/
private def B : M := vecMulVec ![1, Complex.I] (star ![1, Complex.I])

private lemma dp (i) : (D i).PosSemidef := .outer_self_conj _
private lemma bp : B.PosSemidef := .outer_self_conj _

private lemma d_apply (i a b : Fin 2) : D i a b =
    if a = i ∧ b = i then 1 else 0 := by
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [D, vecMulVec_apply, ha, hb]

private lemma b_apply (a b : Fin 2) : B a b = ![1, Complex.I] a * star (![1, Complex.I] b) := rfl

private lemma dsum : D 0 + D 1 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.add_apply, d_apply, Matrix.one_apply]

/-- Two mixed states: half a basis state plus half the same nonreal coherent pure state. -/
private noncomputable def rho (i : Fin 2) : MState (Fin 2) := by
  let A := (1 / 2 : ℂ) • D i + (1 / 4 : ℂ) • B
  have pos : A.PosSemidef := ((dp i).smul (show (0 : ℂ) ≤ 1 / 2 by positivity)).add
    (bp.smul (show (0 : ℂ) ≤ 1 / 4 by positivity))
  refine ⟨⟨A, pos.1⟩, HermitianMat.zero_le_iff.mpr pos, ?_⟩
  change A.trace.re = 1; fin_cases i <;> norm_num [A, Matrix.trace, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.add_apply, d_apply, b_apply, Complex.I_sq,
    Complex.mul_re, Complex.mul_im]

private lemma rho_mat (i) : (rho i).m = (1 / 2 : ℂ) • D i + (1 / 4 : ℂ) • B := rfl

/-- The third preparation has zero prior probability. -/
private noncomputable def prior : ProbDistribution (Fin 3) :=
  .mk' ![1 / 2, 1 / 2, 0] (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three])
/-- The unused label can even repeat an input state. -/
private noncomputable def states : Fin 3 → MState (Fin 2) := ![rho 0, rho 1, rho 0]
/-- Computational readout for the two likely labels; the third outcome has zero effect. -/
private noncomputable def readout : POVM (Fin 3) (Fin 2) where
  mats := ![⟨D 0, (dp 0).1⟩, ⟨D 1, (dp 1).1⟩, 0]
  nonneg := by
    intro i; fin_cases i <;> first | exact HermitianMat.zero_le_iff.mpr (dp _) | exact le_rfl
  normalized := by
    let X : HermitianMat (Fin 2) ℂ := ⟨D 0, (dp 0).1⟩
    let Y : HermitianMat (Fin 2) ℂ := ⟨D 1, (dp 1).1⟩
    rw [Fin.sum_univ_three]; change X + Y + 0 = 1; rw [add_zero]
    exact HermitianMat.ext ((HermitianMat.mat_add X Y).trans dsum)

private lemma readout_mat (i) : (readout.mats i).mat = ![D 0, D 1, 0] i := by fin_cases i <;> rfl

/-- Candidate certificate. -/
private noncomputable def G : M := (1 / 4 : ℂ) • 1 + (1 / 8 : ℂ) • B

private lemma cert : scoreOperator prior states readout = G := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [scoreOperator, Fin.sum_univ_three, readout_mat, states, rho_mat, prior,
      ProbDistribution.mk', ProbDistribution.funlike_apply, G, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, d_apply, b_apply, Complex.I_sq] <;> ring


private lemma slack (i : Fin 3) :
    G - (((prior i : ℝ) : ℂ) • (states i).m) = ![(1 / 4 : ℂ) • D 1, (1 / 4 : ℂ) • D 0, G] i := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [prior, ProbDistribution.mk', ProbDistribution.funlike_apply, states, rho_mat, G,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      d_apply, b_apply] <;> ring

-- The certificate proves optimality among all three-outcome POVMs, including nonprojective ones.
example : ∀ F : POVM (Fin 3) (Fin 2), success prior states F ≤ success prior states readout := by
  have pos : G.PosSemidef := (PosSemidef.one.smul (show (0 : ℂ) ≤ 1 / 4 by positivity)).add
    (bp.smul (show (0 : ℂ) ≤ 1 / 8 by positivity))
  apply (optimal_iff ..).mpr; rw [cert]; refine ⟨pos.1, fun j ↦ ?_⟩; rw [slack]
  fin_cases j <;> first | exact (dp _).smul (show (0 : ℂ) ≤ 1 / 4 by positivity) | exact pos

-- The mixed preparations do not commute; computational readout nevertheless succeeds with 3/4.
example : (rho 0).m * (rho 1).m ≠ (rho 1).m * (rho 0).m ∧ success prior states readout = 3 / 4 := by
  constructor
  · intro e; have h := congrArg (fun X : M ↦ (X 0 1).im) e
    norm_num [rho_mat, Matrix.mul_apply, Fin.sum_univ_two, d_apply, b_apply, Matrix.add_apply,
      Matrix.smul_apply, Complex.mul_im, Complex.mul_re, Complex.I_sq] at h
  · have measure (i : Fin 3) : ((readout.measure (states i) i) : ℝ) =
        ((readout.mats i).mat * (states i).m).trace.re := HermitianMat.inner_eq_re_trace ..
    unfold success; simp_rw [measure]
    norm_num [readout_mat, prior, ProbDistribution.mk', ProbDistribution.funlike_apply,
      states, rho_mat, Matrix.trace, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, d_apply, b_apply, Complex.mul_re, Complex.mul_im]

/-- The same computational measurement with the first two guesses interchanged. -/
private noncomputable def swapped : POVM (Fin 3) (Fin 2) where
  mats i := readout.mats (Equiv.swap 0 1 i)
  nonneg i := readout.nonneg (Equiv.swap 0 1 i)
  normalized := (Equiv.sum_comp (Equiv.swap 0 1) readout.mats).trans readout.normalized

-- Hermiticity alone is insufficient: swapping the guesses leaves a Hermitian score but makes
-- its difference from the first weighted state negative on the first coordinate vector.
example : (scoreOperator prior states swapped).IsHermitian ∧
    ¬(∀ F : POVM (Fin 3) (Fin 2), success prior states F ≤ success prior states swapped) := by
  have g : scoreOperator prior states swapped = (1 / 8 : ℂ) • B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [scoreOperator, swapped, readout_mat, Equiv.swap_apply_def, Fin.sum_univ_three,
        states, rho_mat, prior, ProbDistribution.mk', ProbDistribution.funlike_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, d_apply,
        b_apply, Complex.I_sq] <;> ring
  refine ⟨g ▸ ((bp.smul (show (0 : ℂ) ≤ 1 / 8 by positivity)).1), fun h ↦ ?_⟩
  have x := ((optimal_iff _ _ _).mp h).2 0
  have h0 := (Complex.nonneg_iff.mp (x.diag_nonneg (i := 0))).1
  rw [g] at h0
  norm_num [prior, ProbDistribution.mk', ProbDistribution.funlike_apply, states, rho_mat,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, d_apply, b_apply] at h0

end PhyslibExtTest.QuantumInfo.MinimumErrorMeasurement
