/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BhatiaSemrl
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Nonsymmetry of complex matrix orthogonality in the operator norm -/

open Matrix Complex WithLp
open scoped Matrix.Norms.L2Operator
open MathlibExt.Analysis.FunctionalAnalysis.BirkhoffJames

namespace BhatiaSemrlTest

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev B : M := diagonal (![I, 0] : Fin 2 → ℂ)

-- The second coordinate witnesses orthogonality of Id to iP. In the reverse direction a
-- purely imaginary perturbation lowers the norm: both resulting diagonal entries have norm 1/2.
example : BirkhoffJamesOrthogonal ℂ (1 : M) B ∧ ¬ BirkhoffJamesOrthogonal ℂ B (1 : M) := by
  constructor
  · apply (birkhoffJamesOrthogonal_iff_exists_unit_vector (1 : M) B).mpr
    let x : EuclideanSpace ℂ (Fin 2) := toLp 2 (Pi.single 1 (1 : ℂ))
    have unit : ‖x‖ = 1 := by simp [x]
    have killed : toEuclideanCLM (𝕜 := ℂ) B x = 0 := by
      rw [show x = _ from rfl, toEuclideanCLM_toLp]
      apply (ofLp_eq_zero 2).mp; funext i
      fin_cases i <;> norm_num [B, mulVec_diagonal, Pi.single_apply]
    refine ⟨x, unit, ?_, ?_⟩
    · simp [unit]
    · rw [killed, inner_zero_right]
  · intro h
    have val : ‖B‖ = 1 := by
      rw [l2_opNorm_diagonal]; apply le_antisymm
      · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro i; fin_cases i <;> norm_num
      · simpa using (norm_le_pi_norm (![I, 0] : Fin 2 → ℂ) 0)
    have pert : B + (-I / 2) • (1 : M) = diagonal (![I / 2, -I / 2] : Fin 2 → ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.one_apply, diagonal]
      ring
    have bound := h (-I / 2)
    rw [pert, val, l2_opNorm_diagonal] at bound
    have half : ‖(![I / 2, -I / 2] : Fin 2 → ℂ)‖ ≤ 1 / 2 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i; fin_cases i <;> norm_num [norm_div]
    linarith

end BhatiaSemrlTest
