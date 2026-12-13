/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.FisherVarianceRoof

noncomputable section
open Matrix Ensemble PhyslibExt.QuantumInfo.FisherVarianceRoof
open scoped Matrix MatrixOrder ComplexOrder NNReal
namespace PhyslibExtTest.QuantumInfo.FisherVarianceRoof

/-- A rank-two state in dimension three. -/
private def l : Fin 3 → ℝ := ![3 / 4, 1 / 4, 0]
private lemma hl (i) : 0 ≤ l i := by fin_cases i <;> norm_num [l]
private def ρ : MState (Fin 3) :=
  let A := diagonal (fun i ↦ (l i : ℂ))
  have h : A.PosSemidef := PosSemidef.diagonal (fun i ↦ by
    change (0 : ℂ) ≤ (l i : ℂ); exact_mod_cast hl i)
  ⟨⟨A, h.1⟩, HermitianMat.zero_le_iff.mpr h, by
    change A.trace.re = 1; norm_num [A, l, Matrix.trace, Fin.sum_univ_succ]⟩
/-- Nonzero diagonal, a nonreal coherence in the support, and a transition to the kernel. -/
private abbrev h : Matrix (Fin 3) (Fin 3) ℂ := !![1, Complex.I, 0; -Complex.I, 3, 2; 0, 2, 0]
private def H : HermitianMat (Fin 3) ℂ := ⟨h, by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [h, conjTranspose_apply]⟩

-- The support–kernel coupling contributes 4 of the 5 units of QFI. Restricting H itself to
-- the first two coordinates would incorrectly give an optimum of 1/4 rather than 5/4.
private lemma spectral_value : fisherInformation ρ H = 5 := by
  have d : ρ.m = diagonal (fun i ↦ (l i : ℂ)) := rfl
  rw [fisherInformation_of_diagonalization ρ H 1 l hl (by simpa using d)]
  simp only [OneMemClass.coe_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    show H.mat = h from rfl]
  norm_num [l, h, Fin.sum_univ_succ]

example : (convex_roof (variance H) ρ : ℝ) = 5 / 4 := by
  rw [(convex_roof_variance ρ H).1, spectral_value]

/-- The weight-3/4 and weight-1/4 spectral ensemble is not the minimizing one. -/
private def spectralEnsemble : PEnsemble (Fin 3) (Fin 2) :=
  ⟨fun i ↦ Ket.basis i.castSucc, ProbDistribution.mk' ![3 / 4, 1 / 4]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])⟩
example : mix (toMEnsemble spectralEnsemble) = ρ ∧
    (pure_average_NNReal (variance H ∘ KetUpToPhase.mk) spectralEnsemble : ℝ) = 2 := by
  constructor
  · apply MState.ext_m; rw [mix_of, Fin.sum_univ_two]
    change (3 / 4 : ℝ) • (MState.pure (Ket.basis (0 : Fin 3))).m +
        (1 / 4 : ℝ) • (MState.pure (Ket.basis (1 : Fin 3))).m = diagonal (fun i ↦ (l i : ℂ))
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [MState.pure_apply, Ket.basis, Ket.apply,
      diagonal_apply, l, Complex.real_smul]
  · change (∑ i : Fin 2, (spectralEnsemble.distr i : ℝ) *
        (variance H (KetUpToPhase.mk (spectralEnsemble.states i)) : ℝ)) = 2
    rw [Fin.sum_univ_two]
    let proj (k : Fin 3) := (MState.pure (Ket.basis k)).m
    change (3 / 4 : ℝ) * (((((h * h) * proj 0).trace.re - (h * proj 0).trace.re ^ 2).toNNReal) : ℝ)+
        (1 / 4 : ℝ) * (((((h * h) * proj 1).trace.re - (h * proj 1).trace.re ^ 2).toNNReal) : ℝ) = 2
    have tr (A : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 3) : (A * proj k).trace = A k k := by
      have elem (i j) : proj k i j = (if k = i then 1 else 0) * (if k = j then 1 else 0) := by
        change (MState.pure (Ket.basis k)).m i j = _; rw [MState.pure_apply]
        split_ifs <;> simp_all [Ket.basis, Ket.apply]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, elem]; simp [mul_ite]
    simp_rw [tr]; norm_num [h, Matrix.mul_apply, Fin.sum_univ_succ, Complex.I_sq]


end PhyslibExtTest.QuantumInfo.FisherVarianceRoof
