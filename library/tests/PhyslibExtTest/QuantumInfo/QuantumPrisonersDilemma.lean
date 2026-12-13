/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.QuantumPrisonersDilemma
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open QuantumDilemma Matrix Real Complex

namespace QuantumDilemmaExamples

-- Even away from maximal entanglement, the two classical players get the usual (5,0)
-- when Alice defects and Bob cooperates, not the reversed payoffs.
example : payoff (π / 3) π 0 0 0 0 = 5 ∧ payoff (π / 3) π 0 0 0 1 = 0 := by
  exact (classical_recovery (π / 3)).2 false true

-- Against Q, Q attains 3; C gives 1; D gives 0. An interior deviation gives 1, not 3.
example : payoff (π / 2) 0 (π / 2) 0 (π / 2) 0 = 3 ∧
    payoff (π / 2) 0 0 0 (π / 2) 0 = 1 ∧ payoff (π / 2) π 0 0 (π / 2) 0 = 0 ∧
    payoff (π / 2) (π / 2) (π / 4) 0 (π / 2) 0 = 1 := by
  simp_rw [fun a u ↦ (deviation_payoffs (π / 2) a u (Or.inl rfl)).1]
  rw [show π / 2 / 2 = π / 4 by ring]
  norm_num [Real.cos_pi_div_four, Real.sin_pi_div_four, div_pow, Real.sq_sqrt]

-- At a nonclassical symmetric profile, reversing the entangler sign changes the measured
-- distribution. The minus sign of v4 (7) puts all mass on CD/DC; the plus sign gives DD.
example : let P := fun γ ↦ outcomeProbability γ (π / 2) (π / 4) (π / 2) (π / 4)
    P (π / 2) (0, 1) = 1 / 2 ∧ P (π / 2) (1, 1) = 0 ∧ P (-(π / 2)) (1, 1) = 1 := by
  intro P
  have h (g : ℝ) := (outcome_law g (π / 2) (π / 4) (π / 2) (π / 4)).1
  have phase : Complex.exp ((↑(π / 4 : ℝ) : ℂ) * I) * ↑(Real.cos (π / 2 / 2)) =
      ⟨1 / 2, 1 / 2⟩ := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show π / 2 / 2 = π / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  dsimp only [P]; rw [h _ (0, 1), h _ (1, 1), h _ (1, 1), phase]
  rw [show π / 2 / 2 = π / 4 by ring]
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [Real.sin_pi_div_four, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end QuantumDilemmaExamples
