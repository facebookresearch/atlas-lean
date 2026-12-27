/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.QubitAntidistinguishability

noncomputable section
open Matrix PhyslibExt.QuantumInfo.QubitAntidistinguishability
namespace PhyslibExtTest.QuantumInfo.QubitAntidistinguishability

/-- Package a real unit row as a complex ket. -/
private def ket (v : Fin 2 → ℝ) (h : ∑ k, v k ^ 2 = 1) : Ket Qubit :=
  ⟨fun k ↦ (v k : ℂ), by simpa [Complex.sq_norm, Complex.normSq_ofReal, pow_two] using h⟩
private abbrev z := ket ![1, 0] (by norm_num [Fin.sum_univ_two])
private abbrev o := ket ![0, 1] (by norm_num [Fin.sum_univ_two])
private abbrev tilted := ket ![3 / 5, 4 / 5] (by norm_num [Fin.sum_univ_two])
/-- Three unit rays with Bloch vectors spaced by 120 degrees. -/
private def trine (i : Fin 3) : Ket Qubit :=
  let r := Real.sqrt 3 / 2
  ket (![![1, 0], ![1 / 2, r], ![1 / 2, -r]] i) (by
    fin_cases i <;> norm_num [r, Fin.sum_univ_two, div_pow, Real.sq_sqrt])
private lemma entry (v : Ket Qubit) (i j : Qubit) :
    (MState.pure v).M.mat i j = v.vec i * star (v.vec j) := rfl

-- The three complementary effects are 2/3 times the complementary projectors.
example : Antidistinguishable trine := by
  apply (iff_positive_resolution _).2; refine ⟨fun _ ↦ 2 / 3, fun _ ↦ by norm_num, ?_⟩
  apply HermitianMat.ext
  ext i j
  rw [Fin.sum_univ_three]
  simp only [HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.add_apply, Matrix.smul_apply,
    entry, HermitianMat.mat_one]
  fin_cases i <;> fin_cases j <;> simp [trine, ket, RCLike.star_def, Complex.real_smul]
  all_goals ring_nf
  norm_num [← Complex.ofReal_pow, Real.sq_sqrt]

-- Orthogonal pair: use unit weights.
example : Antidistinguishable (![z, o] : Fin 2 → Ket Qubit) := by
  apply (iff_positive_resolution _).2; refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
  apply HermitianMat.ext
  ext i j
  rw [Fin.sum_univ_two]
  simp only [one_smul, HermitianMat.mat_add, Matrix.add_apply, entry, HermitianMat.mat_one]
  fin_cases i <;> fin_cases j <;> norm_num [z, o, ket, Matrix.one_apply]

-- The off-diagonal entry of any positive weighted sum for this pair is nonzero.
private lemma biased_fails : ¬Antidistinguishable (![z, tilted] : Fin 2 → Ket Qubit) := by
  intro h; obtain ⟨t, tp, e⟩ := (iff_positive_resolution _).1 h
  have off := congrArg (fun A : HermitianMat Qubit ℂ ↦ (A.mat 0 1).re) e
  rw [Fin.sum_univ_two] at off
  simp only [HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.add_apply, Matrix.smul_apply,
    entry, HermitianMat.mat_one] at off
  norm_num [z, tilted, ket, RCLike.star_def, Complex.real_smul, Matrix.one_apply,
    Complex.mul_re] at off
  linarith [tp 1]

example : ∃ y : Ket Qubit, (MState.pure y).M ≠ (MState.pure z).M ∧
    (MState.pure y).M ≠ (MState.pure tilted).M ∧
    Antidistinguishable (fun i : Option (Fin 2) ↦ i.elim y (![z, tilted])) := by
  obtain ⟨y, hy, ok⟩ := exists_new_completion _ biased_fails; exact ⟨y, hy 0, hy 1, ok⟩

-- Adding a third ray to the orthogonal pair breaks strict positivity: an unused third
-- outcome could pass the zero-on-own-input test, but it would never be reported.
example : ¬Antidistinguishable (![z, o, tilted] : Fin 3 → Ket Qubit) := by
  intro h; obtain ⟨t, tp, e⟩ := (iff_positive_resolution _).1 h
  have off := congrArg (fun A : HermitianMat Qubit ℂ ↦ (A.mat 0 1).re) e
  rw [Fin.sum_univ_three] at off
  simp only [HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.add_apply, Matrix.smul_apply,
    entry, HermitianMat.mat_one] at off
  norm_num [z, o, tilted, ket, RCLike.star_def, Complex.real_smul, Matrix.one_apply,
    Complex.mul_re] at off
  linarith [tp 2]

end PhyslibExtTest.QuantumInfo.QubitAntidistinguishability
