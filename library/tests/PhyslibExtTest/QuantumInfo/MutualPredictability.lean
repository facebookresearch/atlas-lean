/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.MutualPredictability
import MathlibExt.QuantumInformation.Finite.QuantumFourierTransform

noncomputable section
open Matrix Complex PhyslibExt.QuantumInfo.MutualPredictability
open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
namespace PhyslibExtTest.QuantumInfo.MutualPredictability

/-- Scores realized by separable states in paired settings. -/
private abbrev scores {d m} (A B : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :=
  {s : ℝ | ∃ ρ : MState (Fin d × Fin d), ρ.IsSeparable ∧ s = ∑ k, coincidence (A k) (B k) ρ}

/-- A common phase on the Pauli columns avoids radicals in the transition amplitudes. -/
private abbrev w : ℂ := ⟨1 / 2, 1 / 2⟩
/-- Eigenbasis of the Pauli X observable. -/
private def xb : unitaryGroup (Fin 2) ℂ :=
  ⟨!![w, w; w, -w], by
    apply mem_unitaryGroup_iff.mpr; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [w, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, RCLike.star_def,
        Matrix.one_apply, Complex.mul_re, Complex.mul_im]⟩
/-- Eigenbasis of Pauli Y, with genuinely complex relative phases. -/
private def yb : unitaryGroup (Fin 2) ℂ :=
  ⟨!![w, w; I * w, -(I * w)], by
    apply mem_unitaryGroup_iff.mpr; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [w, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, RCLike.star_def,
        Matrix.one_apply, Complex.mul_re, Complex.mul_im]⟩
/-- The Z, X and Y bases, in that order. -/
private def pauli : Fin 3 → unitaryGroup (Fin 2) ℂ := ![1, xb, yb]
private lemma pauli_mub : PairwiseUnbiased pauli := by
  intro k l h i j; fin_cases k <;> fin_cases l <;> try exact (h rfl).elim
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [pauli, xb, yb, w, Complex.normSq_apply, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, RCLike.star_def, Matrix.one_apply, Complex.mul_re, Complex.mul_im]
/-- The first two of the Pauli settings. -/
private abbrev zx (k : Fin 2) := pauli k.castSucc
private lemma zx_mub : PairwiseUnbiased zx :=
  fun k l h ↦ pauli_mub k.castSucc l.castSucc (fun eq ↦ h (Fin.castSucc_injective _ eq))

example : IsGreatest (scores zx zx) (3 / 2) := by
  convert separable_maximum zx zx zx_mub zx_mub using 1; norm_num
example : IsGreatest (scores pauli pauli) 2 := by
  convert separable_maximum pauli pauli pauli_mub pauli_mub using 1; norm_num

/-- Isotropic input in the two-qubit experiment. -/
private abbrev iso (α : Prob) := Mixable.mix α (MState.pure (Ket.MES (Fin 2))) MState.uniform
example (α : Prob) : (3 / 2 < ∑ k, coincidence (zx k) (UnitaryGroup.map_star (zx k)) (iso α)) ↔
    (1 / 2 : ℝ) < α := by
  convert (isotropic_threshold (by decide) zx zx_mub α).2.1 using 1; norm_num
example (α : Prob) : (2 < ∑ k, coincidence (pauli k) (UnitaryGroup.map_star (pauli k)) (iso α)) ↔
    (1 / 3 : ℝ) < α := by
  convert (isotropic_threshold (by decide) pauli pauli_mub α).2.1 using 1; norm_num

/-- The coordinate and Fourier bases of a qutrit. -/
private def qutrit : Fin 2 → unitaryGroup (Fin 3) ℂ :=
  ![1, ⟨qftMatrix 3, qftMatrix_mem_unitaryGroup 3⟩]
private lemma fourier_flat (i j : Fin 3) : Complex.normSq (qftMatrix 3 i j) = 1 / 3 := by
  rw [qftMatrix_apply, ← Complex.sq_norm, norm_mul, Complex.norm_exp]
  have h : (2 * (Real.pi : ℂ) * I * (i : ℕ) * (j : ℕ) / 3).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  push_cast
  rw [h, Real.exp_zero, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (by norm_num)]; norm_num
private lemma qutrit_mub : PairwiseUnbiased qutrit := by
  intro k l h i j; fin_cases k <;> fin_cases l <;> try exact (h rfl).elim
  · simpa [qutrit] using fourier_flat i j
  · simpa [qutrit, Matrix.conjTranspose_apply, RCLike.star_def] using fourier_flat j i
example : IsGreatest (scores qutrit qutrit) (4 / 3) := by
  convert separable_maximum qutrit qutrit qutrit_mub qutrit_mub using 1; norm_num

-- With only one setting, arbitrary local bases can be paired and the maximum is attained.
example {d : ℕ} [NeZero d] (a b : Fin 1 → unitaryGroup (Fin d) ℂ) :
    IsGreatest (scores a b) 1 := by
  have trivial (A : Fin 1 → unitaryGroup (Fin d) ℂ) : PairwiseUnbiased A := by
    intro i j h; exact (h (Subsingleton.elim i j)).elim
  simpa [scores] using separable_maximum a b (trivial a) (trivial b)

end PhyslibExtTest.QuantumInfo.MutualPredictability
