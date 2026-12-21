/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.InvariantCompression
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix

namespace InvariantCompressionTest

private def fine : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 1; 1, 0, 0]
private def membership : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 0; 0, 1]
private def coarse : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
private def weights : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 5]

private theorem membership_injective : Function.Injective membership.mulVec := by
  intro x y h
  funext i
  fin_cases i
  · simpa [membership, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using
      congrFun h (0 : Fin 3)
  · simpa [membership, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using
      congrFun h (2 : Fin 3)

private theorem intertwines : fine * membership = membership * coarse := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fine, membership, coarse, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem weights_posDef : weights.PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

private theorem fine_stochastic : fine ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [fine]
  · intro i
    fin_cases i <;> norm_num [fine, Fin.sum_univ_succ]

private theorem membership_one : membership *ᵥ 1 = 1 := by
  funext i
  fin_cases i <;> norm_num [membership, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

-- A genuinely rectangular projection with nonuniform positive weights.
example : invariantCompression fine weights membership = coarse :=
  invariantCompression_eq_of_mul_eq weights_posDef membership_injective intertwines

example : invariantCompression fine (1 : Matrix (Fin 3) (Fin 3) ℝ) membership = coarse :=
  invariantCompression_eq_of_mul_eq Matrix.PosDef.one membership_injective intertwines

-- The transient chain makes the third iterate differ from both zero and one step.
private noncomputable def transientFine : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, 0, 1; 1 / 2, 0, 1 / 2]
private noncomputable def transientCoarse : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1 / 2, 1 / 2]

private theorem transient_intertwines : transientFine * membership = membership * transientCoarse := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transientFine, membership, transientCoarse, Matrix.mul_apply, Fin.sum_univ_succ]

example : ((![1, 0, 0] : Fin 3 → ℝ) ᵥ* transientFine) ᵥ* membership = ![0, 1] := by
  funext i
  fin_cases i <;> norm_num [transientFine, membership, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

example : ((![1, 0, 0] : Fin 3 → ℝ) ᵥ* transientFine ^ 3) ᵥ* membership = ![1 / 4, 3 / 4] := by
  rw [vecMul_pow_invariantCompression weights_posDef membership_injective transient_intertwines,
    invariantCompression_eq_of_mul_eq weights_posDef membership_injective transient_intertwines]
  funext i
  fin_cases i <;>
    norm_num [pow_succ, transientCoarse, membership, Matrix.vecMul, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_succ]

example : invariantCompression fine weights membership ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  refine invariantCompression_mem_rowStochastic weights_posDef membership_injective
    (one_vecMul_of_mem_rowStochastic fine_stochastic) membership_one ?_
  rw [invariantCompression_eq_of_mul_eq weights_posDef membership_injective intertwines]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [coarse]

-- The alternating macro-state vector has eigenvalue -1, lifted to the three fine states.
example : fine *ᵥ (membership *ᵥ ![1, -1]) = (-1 : ℝ) • (membership *ᵥ ![1, -1]) := by
  apply (invariantCompression_mulVec_eq_smul_iff weights_posDef membership_injective
    intertwines (-1) ![1, -1]).mp
  rw [invariantCompression_eq_of_mul_eq weights_posDef membership_injective intertwines]
  funext i
  fin_cases i <;> norm_num [coarse, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

-- A partition of unity does not force the compression to have nonnegative entries.
private noncomputable def mixed : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 / 3, 2 / 3]
private noncomputable def signedCoarse : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 3, 2 / 3; 4 / 3, -1 / 3]

private theorem mixed_injective : Function.Injective mixed.mulVec := by
  intro x y h
  have h₀ := congrFun h (0 : Fin 2)
  have h₁ := congrFun h (1 : Fin 2)
  norm_num [mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁
  funext i
  fin_cases i
  · exact h₀
  · change x (1 : Fin 2) = y (1 : Fin 2)
    rw [h₀] at h₁
    linarith only [h₁]

private theorem signed_intertwines : coarse * mixed = mixed * signedCoarse := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coarse, mixed, signedCoarse, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem mixed_one : mixed *ᵥ 1 = 1 := by
  funext i
  fin_cases i <;> norm_num [mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem coarse_stochastic : coarse ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [coarse]
  · intro i
    fin_cases i <;> norm_num [coarse, Fin.sum_univ_succ]

example : invariantCompression coarse 1 mixed *ᵥ 1 = 1 ∧
    invariantCompression coarse 1 mixed ∉ Matrix.rowStochastic ℝ (Fin 2) := by
  constructor
  · exact invariantCompression_mulVec_one Matrix.PosDef.one mixed_injective
      (one_vecMul_of_mem_rowStochastic coarse_stochastic) mixed_one
  · rw [invariantCompression_eq_of_mul_eq Matrix.PosDef.one mixed_injective signed_intertwines]
    intro h
    have h₁₁ := Matrix.nonneg_of_mem_rowStochastic h (i := 1) (j := 1)
    norm_num [signedCoarse] at h₁₁

-- The span of this membership matrix is not invariant under `fine`, but row sums survive.
private noncomputable def nonInvariantMembership : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 1 / 2, 1 / 2; 0, 1]

private theorem nonInvariantMembership_injective :
    Function.Injective nonInvariantMembership.mulVec := by
  intro x y h
  funext i
  fin_cases i
  · simpa [nonInvariantMembership, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using
      congrFun h (0 : Fin 3)
  · simpa [nonInvariantMembership, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using
      congrFun h (2 : Fin 3)

example : (¬ ∃ Λ, fine * nonInvariantMembership = nonInvariantMembership * Λ) ∧
    invariantCompression fine 1 nonInvariantMembership *ᵥ 1 = 1 := by
  constructor
  · rintro ⟨Λ, h⟩
    have h₀ := congrFun (congrFun h (0 : Fin 3)) (0 : Fin 2)
    have h₁ := congrFun (congrFun h (1 : Fin 3)) (0 : Fin 2)
    have h₂ := congrFun (congrFun h (2 : Fin 3)) (0 : Fin 2)
    norm_num [fine, nonInvariantMembership, Matrix.mul_apply, Fin.sum_univ_succ] at h₀ h₁ h₂
    linarith only [h₀, h₁, h₂]
  · apply invariantCompression_mulVec_one Matrix.PosDef.one nonInvariantMembership_injective
      (one_vecMul_of_mem_rowStochastic fine_stochastic)
    funext i
    fin_cases i <;>
      norm_num [nonInvariantMembership, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end InvariantCompressionTest
