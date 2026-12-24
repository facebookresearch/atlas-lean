/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.EnsembleOverlapEntropy

noncomputable section
open Matrix Ensemble PhyslibExt.QuantumInfo.EnsembleOverlapEntropy
namespace PhyslibExtTest.QuantumInfo.EnsembleOverlapEntropy

private def zeroKet : Ket Qubit := ⟨![1, 0], by norm_num [Fin.sum_univ_two]⟩
private def oneKet : Ket Qubit := ⟨![0, 1], by norm_num [Fin.sum_univ_two]⟩
private def tilted : Ket Qubit := ⟨![⟨0, 3 / 5⟩, ⟨4 / 5, 0⟩], by
  norm_num [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]⟩
private def pair (v : Ket Qubit) (p : ProbDistribution (Fin 2)) : PEnsemble Qubit (Fin 2) :=
  ⟨![zeroKet, v], p⟩
private lemma tilted_dot : Braket.dot zeroKet tilted = Complex.mk 0 (3 / 5) := by
  change (∑ k, star (zeroKet.vec k) * tilted.vec k) = _
  rw [Fin.sum_univ_two]; change star (1 : ℂ) * Complex.mk 0 (3 / 5) + star 0 * _ = _
  simp

-- The new overlap is imaginary: it is its magnitude, not its real part, that increases.
example : ‖Braket.dot zeroKet tilted‖ = 3 / 5 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, tilted_dot]
  norm_num [Complex.normSq_apply]

-- With arbitrary common priors, tilting one of two orthogonal signals cannot raise entropy.
example (p : ProbDistribution (Fin 2)) :
    Sᵥₙ (Ensemble.mix (toMEnsemble (pair tilted p))) ≤
      Sᵥₙ (Ensemble.mix (toMEnsemble (pair oneKet p))) := by
  apply qubit_entropy_antitone (pair oneKet p) (pair tilted p) rfl
  intro i j h; fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | apply le_trans _ (norm_nonneg _)
  · change ‖∑ k, star (zeroKet.vec k) * oneKet.vec k‖ ≤ 0
    rw [Fin.sum_univ_two]; change ‖star (1 : ℂ) * 0 + star 0 * 1‖ ≤ 0; simp
  · change ‖∑ k, star (oneKet.vec k) * zeroKet.vec k‖ ≤ 0
    rw [Fin.sum_univ_two]; change ‖star (0 : ℂ) * 1 + star 1 * 0‖ ≤ 0; simp

-- In dimension three the strict failure is not caused by changing the label distribution.
example : ∃ e f : PEnsemble (Fin 3) (Fin 3), e.distr = f.distr ∧
    (∀ i j, i ≠ j → ‖Braket.dot (e.states i) (e.states j)‖ <
      ‖Braket.dot (f.states i) (f.states j)‖) ∧
    Sᵥₙ (Ensemble.mix (toMEnsemble e)) < Sᵥₙ (Ensemble.mix (toMEnsemble f)) := by
  obtain ⟨e, f, he, hf, pairs, _, _, ent⟩ := exists_qutrit_reversal
  refine ⟨e, f, he.trans hf.symm, ?_, ent⟩
  intro i j h; obtain ⟨lo, hi⟩ := pairs i j h; rw [lo, hi]; norm_num

end PhyslibExtTest.QuantumInfo.EnsembleOverlapEntropy
