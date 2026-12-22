/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.LyapunovEquation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of the Lyapunov equation on symmetric matrices with zero column sums

The chain on two states that jumps from state `0` to the absorbing state `1` at rate `1` has
transposed generator `L = !![-1, 0; 1, 0]`, whose kernel is spanned by `![0, 1]`, a null vector
with a zero entry. The test checks that `F = !![1, -1; -1, 1]` lies in `𝒴`, that
`!![1, 2; 3, 4]` does not, and that every `C ∈ 𝒴` with `L C + C Lᵀ = F` equals `-(1/2) F`.
-/

open Finset Matrix ProbabilityTheory

namespace MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.LyapunovEquation

/-- The transposed generator of the absorbing two-state chain. -/
private def absorbingL : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 1, 0]

/-- The symmetric matrix with zero column sums on two states. -/
local notation "unitY" => (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ)

/-- `F = !![1, -1; -1, 1]` lies in `𝒴` and `!![1, 2; 3, 4]` does not; for the absorbing chain,
every `C ∈ 𝒴` with `L C + C Lᵀ = F` equals `-(1/2) F`. -/
example : unitY ∈ symmZeroColSum (Fin 2) ∧ !![1, 2; 3, 4] ∉ symmZeroColSum (Fin 2) ∧
    ∀ C, C ∈ symmZeroColSum (Fin 2) ∧ absorbingL * C + C * absorbingLᵀ = unitY →
      C = -(1 / 2 : ℝ) • unitY := by
  -- `F = unitY` is symmetric with zero column sums; `!![1, 2; 3, 4]` is not.
  have hF : unitY ∈ symmZeroColSum (Fin 2) := by
    rw [mem_symmZeroColSum]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro j; fin_cases j <;> simp [Fin.sum_univ_two]
  have hnot : !![1, 2; 3, 4] ∉ symmZeroColSum (Fin 2) := fun h => by
    have h0 := (mem_symmZeroColSum.1 h).2 0
    norm_num [Fin.sum_univ_two] at h0
  -- the hypotheses of Lemma 1 for the absorbing chain
  have hT : absorbingLᵀ = !![-1, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hL : IsRateMatrix absorbingLᵀ := by
    rw [hT]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · fin_cases i <;> simp [Fin.sum_univ_two]
  have hnull : absorbingL *ᵥ ![0, 1] = 0 := by
    ext i; fin_cases i <;> simp [absorbingL, mulVec, dotProduct, Fin.sum_univ_two]
  have hv : (⟨![0, 1], by simpa using hnull⟩ : LinearMap.ker absorbingL.mulVecLin) ≠ 0 :=
    fun h => by simpa using congrFun (congrArg Subtype.val h) 1
  have hker : Module.finrank ℝ (LinearMap.ker absorbingL.mulVecLin) = 1 := by
    refine (finrank_eq_one_iff_of_ne_zero' _ hv).2 fun w => ⟨w.1 1, Subtype.ext ?_⟩
    have h0 : absorbingL *ᵥ w.1 = 0 := w.2
    have hw0 : w.1 0 = 0 := by
      have := congrFun h0 0
      simpa [absorbingL, mulVec, dotProduct, Fin.sum_univ_two] using this
    ext i; fin_cases i <;> simp [hw0]
  have huniq := existsUnique_lyapunov_mem_symmZeroColSum hL hker hnull
    (by simp [funext_iff]) (fun i => by fin_cases i <;> norm_num) hF
  -- `-(1/2) F` solves the equation, so it is the solution
  have hsol : -(1 / 2 : ℝ) • unitY ∈ symmZeroColSum (Fin 2) ∧
      absorbingL * (-(1 / 2 : ℝ) • unitY) + (-(1 / 2 : ℝ) • unitY) * absorbingLᵀ = unitY := by
    refine ⟨Submodule.smul_mem _ _ hF, ?_⟩
    rw [hT]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [absorbingL, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hF, hnot, fun C hC => huniq.unique hC hsol⟩

end MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.LyapunovEquation
