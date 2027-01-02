/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.MaximumConfidence

noncomputable section
open Matrix Ensemble HermitianMat PhyslibExt.QuantumInfo.MaximumConfidence
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace
namespace PhyslibExtTest.QuantumInfo.MaximumConfidence

/-- The two qutrit kets occupy the same proper subspace and have opposite relative phases
between the first two entries. -/
private def φ (k : Fin 2) : Ket (Fin 3) where
  vec := ![3 / 5, (if k = 0 then 1 else - 1 : ℂ) * 4 * Complex.I / 5, 0]
  normalized' := by fin_cases k <;> norm_num [Fin.sum_univ_three, norm_div, norm_mul]
/-- Interchange the mixing weights for the two signals. -/
private def w (j : Fin 2) := ProbDistribution.mk' (fun k : Fin 2 ↦ if j = k then 3 / 4 else 1 / 4)
  (fun k ↦ by split_ifs <;> norm_num) (by fin_cases j <;> norm_num [Fin.sum_univ_two])
/-- The declared label is a mixed signal, not one of its pure components. -/
private def signal (j : Fin 2) := mix (toMEnsemble (⟨φ, w j⟩ : PEnsemble (Fin 3) (Fin 2)))
/-- Both noncommuting mixed signals have prior one half. -/
private def e : MEnsemble (Fin 3) (Fin 2) := ⟨signal, ProbDistribution.uniform⟩
private lemma state_formula (j : Fin 2) : (signal j).M = (w j 0 : ℝ) • (MState.pure (φ 0)).M+
    (w j 1 : ℝ) • (MState.pure (φ 1)).M := by
  apply HermitianMat.ext; rw [MState.mat_M, signal, mix_of, Fin.sum_univ_two]; rfl
private lemma mean_formula : (mix e).M =
    (1 / 2 : ℝ) • (signal 0).M + (1 / 2 : ℝ) • (signal 1).M := by
  apply HermitianMat.ext; rw [MState.mat_M, mix_of, Fin.sum_univ_two]; rfl
private lemma prior (j : Fin 2) : (e.distr j : ℝ) = 1 / 2 := by
  norm_num [e, ProbDistribution.uniform_def]
private lemma dual_gap (j : Fin 2) : (3 / 4 : ℝ) • (mix e).M - (1 / 2 : ℝ) • (signal j).M=
    (1 / 4 : ℝ) • (MState.pure (φ (1 - j))).M := by
  rw [mean_formula]; simp_rw [state_formula]
  fin_cases j <;> norm_num [w, ProbDistribution.mk'] <;> module
/-- A normalized detection direction orthogonal to the negative-phase component. -/
private def detect : Ket (Fin 3) where
  vec := ![4 / 5, 3 * Complex.I / 5, 0]
  normalized' := by norm_num [Fin.sum_univ_three, norm_mul, norm_div]
/-- Rank-one detection effect used to certify the lower bound independently. -/
private abbrev D := (MState.pure detect).M
private lemma detect_pure (k : Fin 2) :
    inner ℝ D (MState.pure (φ k)).M = if k = 0 then 576 / 625 else 0 := by
  rw [inner_eq_re_trace]; fin_cases k <;>
    norm_num [D, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
      MState.pure_apply, MState.mat_M, detect, φ, Ket.apply,
      Complex.mul_re, Complex.mul_im, map_ofNat]
private lemma denominator : inner ℝ D (mix e).M = 288 / 625 := by
  rw [mean_formula, state_formula, state_formula]
  norm_num [HermitianMat.inner_add_right, HermitianMat.inner_smul_right,
    detect_pure, w, ProbDistribution.mk']
private lemma conf0 : spectralValue e 0 = 3 / 4 := by
  obtain ⟨great, _⟩ := maximum_confidence e (fun i ↦ by rw [prior]; norm_num)
  apply le_antisymm
  · obtain ⟨E, hE, _, pos, sc⟩ := (great 0).1
    have h : (1 / 2 : ℝ) • (signal 0).M ≤ (3 / 4 : ℝ) • (mix e).M :=
      sub_nonneg.mp ((dual_gap 0) ▸ smul_nonneg (by norm_num)
        (MState.pure (φ (1 - 0))).nonneg)
    rw [sc, prior]; apply (div_le_iff₀ pos).mpr
    change (1 / 2 : ℝ) * inner ℝ E (signal 0).M ≤ (3 / 4) * inner ℝ E (mix e).M
    simpa only [HermitianMat.inner_smul_right] using HermitianMat.inner_mono hE h
  · apply (great 0).2; refine ⟨D, (MState.pure detect).nonneg, (MState.pure detect).le_one, ?_, ?_⟩
    · rw [denominator]; norm_num
    · rw [prior, denominator]; change _ = (1 / 2) * inner ℝ D (signal 0).M / (288 / 625)
      rw [state_formula, HermitianMat.inner_add_right, HermitianMat.inner_smul_right,
        HermitianMat.inner_smul_right, detect_pure, detect_pure]
      norm_num [w, ProbDistribution.mk']

-- The formula for a singular mean gives 3/4, and this is attained in a measurement whose
-- other conclusive outcome also has positive probability and achieves its own optimum.
example : ∃ Λ : POVM (Option (Fin 2)) (Fin 3),
    (∀ j, 0 < (Λ.measure (mix e) (some j) : ℝ)) ∧
    (e.distr 0 : ℝ) * (Λ.measure (signal 0) (some 0) : ℝ) /
      (Λ.measure (mix e) (some 0) : ℝ) = 3 / 4 ∧
    (e.distr 1 : ℝ) * (Λ.measure (signal 1) (some 1) : ℝ) /
      (Λ.measure (mix e) (some 1) : ℝ) = spectralValue e 1 := by
  obtain ⟨Λ, h⟩ := (maximum_confidence e (fun j ↦ by rw [prior]; norm_num)).2
  exact ⟨Λ, fun j ↦ (h j).1, (h 0).2.trans conf0, (h 1).2⟩

-- The third coordinate projector is a legitimate nonzero effect, but conditioning on it
-- would condition on an impossible event.
example : inner ℝ (MState.pure (Ket.basis (2 : Fin 3))).M (mix e).M = 0 := by
  rw [mean_formula]
  simp_rw [state_formula, HermitianMat.inner_add_right, HermitianMat.inner_smul_right]
  have z (j : Fin 2) :
      inner ℝ (MState.pure (Ket.basis (2 : Fin 3))).M (MState.pure (φ j)).M = 0 := by
    rw [inner_eq_re_trace]; fin_cases j <;>
      norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
        MState.pure_apply, MState.mat_M, Ket.basis, φ, Ket.apply]
  simp [HermitianMat.inner_add_right, HermitianMat.inner_smul_right, z]

end PhyslibExtTest.QuantumInfo.MaximumConfidence
