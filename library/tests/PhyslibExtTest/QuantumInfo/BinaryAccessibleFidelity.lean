/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.BinaryAccessibleFidelity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open Matrix Complex Finset BinaryAccessibleFidelity
open scoped Matrix ComplexOrder

namespace BinaryAccessibleFidelityExamples

local notation "meanFidelity" p:arg q:arg M:arg R:arg =>
  PhyslibExt.QuantumInfo.AccessibleFidelity.meanFidelity
    (ProbDistribution.RandVar.mk (fun b : Bool => cond b p q) ProbDistribution.uniform) M R

/-- A qubit with nonreal overlap $3i/5$ with the first computational basis ket. -/
private def tilted : Ket Qubit := ⟨![(3/5 : ℂ)*I, 4/5], by
  norm_num [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]⟩

private lemma ip : Braket.dot (Ket.basis 0 : Ket Qubit) tilted = (3/5 : ℂ)*I := by
  change ∑ i, star ((Ket.basis 0 : Ket Qubit) i) * tilted i = _
  norm_num [Fin.sum_univ_two, Ket.basis, tilted, Ket.apply]

-- The same binary POVM can attain two different optima: fidelity and correct classification.
example : ∃ (P : POVM Bool Qubit) (R : Bool → MState Qubit),
    meanFidelity (Ket.basis 0) tilted P R = (25+Real.sqrt 481)/50 ∧
    guessProbability (Ket.basis 0) tilted P = 9/10 := by
  obtain ⟨P,R,hF,_,_,hG⟩ := (accessible_fidelity (Ket.basis 0) tilted).2
  refine ⟨P,R,?_,?_⟩
  · have h : Real.sqrt 625 = 25 := by
      rw [show (625:ℝ) = 25^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hF, ip]; norm_num [Real.sqrt_div, h]; ring
  · have h : Real.sqrt 16 = 4 := by
      rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h' : Real.sqrt 25 = 5 := by
      rw [show (25:ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hG, ip]; norm_num [Real.sqrt_div, h, h']

/-- A full-rank replacement with zero Bloch vector. -/
private def mixed : MState Qubit where
  M := (1/2 : ℝ) • 1
  nonneg := smul_nonneg (by norm_num) zero_le_one
  tr := by norm_num [HermitianMat.trace_smul, HermitianMat.trace_one]

/-- Measure in the computational basis half the time; otherwise give a third erasure outcome. -/
private def erasedZ : POVM (Fin 3) Qubit where
  mats := ![(1/2 : ℝ) • (MState.pure (Ket.basis (0:Qubit))).M,
    (1/2 : ℝ) • (MState.pure (Ket.basis (1:Qubit))).M, mixed.M]
  nonneg k := by
    fin_cases k
    · exact smul_nonneg (by norm_num) (MState.pure (Ket.basis (0:Qubit))).nonneg
    · exact smul_nonneg (by norm_num) (MState.pure (Ket.basis (1:Qubit))).nonneg
    · exact mixed.nonneg
  normalized := by
    ext1; rw [HermitianMat.mat_finset_sum, Fin.sum_univ_three]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mixed, HermitianMat.mat_smul, MState.pure_apply,
      Ket.basis, Ket.apply, Matrix.one_apply, Complex.real_smul]

/-- Reprepare the measured basis state, or the maximally mixed state on erasure. -/
private def replacements : Fin 3 → MState Qubit :=
  ![MState.pure (Ket.basis 0), MState.pure (Ket.basis 1), mixed]

-- With a genuinely ternary POVM and mixed replacement, direct Born scoring gives 1587/2500.
example : meanFidelity (Ket.basis 0) tilted erasedZ replacements = 1587/2500 := by
  have sc (p : Ket Qubit) (i : Qubit) :
      inner ℝ (MState.pure (Ket.basis i)).M (MState.pure p).M = ‖p i‖^2 := by
    have h := MState.pure_inner (Ket.basis i) p
    change inner ℝ _ _ = _ at h; rw [h]
    change ‖∑ j, star ((Ket.basis i : Ket Qubit) j)*p j‖^2 = _
    simp [Ket.basis, Ket.apply, apply_ite, ite_mul]
  have mx (p : Ket Qubit) : inner ℝ mixed.M (MState.pure p).M = 1/2 := by
    rw [mixed, HermitianMat.inner_smul_left, HermitianMat.one_inner, MState.tr, mul_one]
  rw [uniform_mean_eq]
  change ∑ k : Fin 3, (inner ℝ (erasedZ.mats k) _ * inner ℝ (replacements k).M _ +
    inner ℝ (erasedZ.mats k) _ * inner ℝ (replacements k).M _)/2 = _
  rw [Fin.sum_univ_three]
  dsimp only [erasedZ, replacements, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [HermitianMat.inner_smul_left, sc]
  norm_num [tilted, Ket.basis, Ket.apply]
  rw [mx _, mx _]; norm_num

-- Identical signals are perfectly reproducible but give no information about their label.
example (p : Ket Qubit) : ∃ (P : POVM Bool Qubit) (R : Bool → MState Qubit),
    meanFidelity p p P R = 1 ∧ guessProbability p p P = 1/2 := by
  obtain ⟨P,R,hF,_,_,hG⟩ := (accessible_fidelity p p).2
  exact ⟨P,R,by simpa [Braket.dot_self_eq_one] using hF,
    by simpa [Braket.dot_self_eq_one] using hG⟩

end BinaryAccessibleFidelityExamples
