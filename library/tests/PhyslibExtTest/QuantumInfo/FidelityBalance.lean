/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.FidelityBalance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open Matrix Complex Finset FidelityBalance
open scoped Matrix Kronecker

namespace FidelityBalanceExamples

/-- Equal-amplitude qubit with relative phase $z$. -/
private def xy (z : ℂ) (hz : ‖z‖ = 1) : Ket (Fin 2) where
  vec i := (Real.sqrt 2 : ℂ)⁻¹ * (if i = 0 then 1 else z)
  normalized' := by norm_num [Fin.sum_univ_two, hz, inv_pow, Real.sq_sqrt]

/-- The two eigenkets of each of $Z,X,Y$, in that order. -/
private def six (j : Fin 6) : Ket (Fin 2) :=
  ![Ket.basis 0, Ket.basis 1, xy 1 (by simp), xy (-1) (by simp),
    xy I (by simp), xy (-I) (by simp)] j

/-- Uniform weights on the six Pauli inputs. -/
private def weights : ProbDistribution (Fin 6) := ProbDistribution.uniform

/-- The corresponding six one-dimensional projectors. -/
private def table (j : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 0], !![0, 0; 0, 1], (1 / 2 : ℂ) • !![1, 1; 1, 1],
    (1 / 2 : ℂ) • !![1, -1; -1, 1], (1 / 2 : ℂ) • !![1, -I; I, 1],
    (1 / 2 : ℂ) • !![1, I; -I, 1]] j

private lemma density (j : Fin 6) : (MState.pure (six j)).m = table j := by
  ext a b; rw [MState.pure_apply]; fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [six, xy, Ket.basis, Ket.apply, table, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt] <;> ring_nf <;>
    norm_num [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt] <;> ring

-- Verify the actual 4×4 tensor-moment identity, not just the mean of these six states.
private lemma pauli_design : HasSwapMoment weights six := by
  unfold HasSwapMoment; dsimp only; simp_rw [density]
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [weights, ProbDistribution.uniform_def, Matrix.sum_apply, table, Fin.sum_univ_succ,
      Matrix.one_apply] <;> ring_nf <;> norm_num

-- One outcome, the identity Kraus operator, and a fixed guess: F=1 but G=1/2.
example : let A := fun _ : Unit ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    outputMean weights six A = 1 ∧ estimateMean weights six A (fun _ ↦ Ket.basis 0) = 1 / 2 := by
  intro A; obtain ⟨hf, hg⟩ := fidelity_formulas weights six pauli_design A (by simp [A])
    (fun _ ↦ Ket.basis 0)
  constructor
  · rw [hf]; norm_num [A, Complex.normSq_ofNat]
  · rw [hg]; norm_num [A, Ket.basis, Fin.sum_univ_two]

-- At t=1, measuring in the basis, repreparing the observed basis state and also using it as the
-- guess has F=G=2/3, unlike the identity instrument.
example : let A := diagonalInstrument 2 1
    outputMean weights six A = 2 / 3 ∧ estimateMean weights six A Ket.basis = 2 / 3 := by
  intro A; obtain ⟨_, hg, hf, _⟩ := diagonal_frontier (by decide : 2 ≤ 2) weights six pauli_design
    (t := 1) (by norm_num) le_rfl
  constructor
  · rw [hf]; norm_num
  · rw [hg]; norm_num

-- An interior boundary point checks both unequal diagonal coefficients and the square-root term.
example : let A := diagonalInstrument 2 (4 / 5)
    estimateMean weights six A Ket.basis = 3 / 5 ∧ outputMean weights six A = 14 / 15 := by
  intro A; obtain ⟨_, hg, hf, _⟩ := diagonal_frontier (by decide : 2 ≤ 2) weights six pauli_design
    (t := 4 / 5) (by norm_num) (by norm_num)
  constructor
  · rw [hg]; norm_num
  · rw [hf]; norm_num [Real.sqrt_div]; field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

end FidelityBalanceExamples
