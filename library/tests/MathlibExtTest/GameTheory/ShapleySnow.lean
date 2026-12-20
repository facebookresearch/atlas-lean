/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ShapleySnow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Orientation, negative value, external deviations and a zero denominator -/

open Convexity Matrix Finset
open MathlibExt.GameTheory.ShapleySnow MathlibExt.GameTheory.ZeroSumLP
open MathlibExt.GameTheory.ZeroSumOptimal

namespace MathlibExtTest.ShapleySnow

private def K : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 1; 0, -2]

private theorem det_K : K.det ≠ 0 := by norm_num [det_fin_two, K]

private theorem inv_K : K⁻¹ = !![-(1/3), -(1/6); 0, -(1/2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two, det_fin_two, K]

private theorem norm_K : (∑ i, ∑ j, K⁻¹ i j)⁻¹ = -1 := by norm_num [inv_K, Fin.sum_univ_two]

private theorem left_K (j : Fin 2) : 0 < ((∑ i, ∑ k, K⁻¹ i k)⁻¹ • (1 ᵥ* K⁻¹)) j := by
  fin_cases j <;> norm_num [norm_K, inv_K, vecMul, dotProduct, Fin.sum_univ_two, vecHead, vecTail]

private theorem right_K (i : Fin 2) : 0 < ((∑ k, ∑ j, K⁻¹ k j)⁻¹ • (K⁻¹ *ᵥ 1)) i := by
  fin_cases i <;> norm_num [norm_K, inv_K, mulVec, dotProduct, Fin.sum_univ_two]

-- The nonsymmetric example distinguishes inverse row sums from inverse column sums.
example : matrixGameValue K = -1 ∧ ∃ p q : StdSimplex ℝ (Fin 2),
    p.weights 0 = 1/3 ∧ q.weights 0 = 1/2 ∧
    (∀ p', IsMaximinStrategy K p' → p' = p) ∧ ∀ q', IsMinimaxStrategy K q' → q' = q := by
  obtain ⟨hv, p, q, ep, eq, hp, hq⟩ := optimal_of_positive_inverse_sums (by decide) det_K left_K right_K
  have form := formulas_of_full_support (by decide) det_K hp hq
    (fun i => ep ▸ left_K i) (fun j => eq ▸ right_K j)
  refine ⟨hv.trans norm_K, p, q, ?_, ?_, form.2.2.2.2.2.2⟩
  · have h := congrFun ep 0
    norm_num [norm_K, inv_K, vecMul, dotProduct, Fin.sum_univ_two, vecHead, vecTail] at h
    exact h
  · have h := congrFun eq 0
    norm_num [norm_K, inv_K, mulVec, dotProduct, Fin.sum_univ_two] at h
    exact h

private def G : Matrix (Fin 3) (Fin 4) ℝ := !![-3, 1, 0, -1; 0, -2, 0, -1; -2, -2, 0, 0]
private abbrev I : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
private abbrev J : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)

-- Neither outside column hurts the row mixture; the fourth column ties the value.
-- The discarded row gives strictly less than the value against the column mixture.
example : matrixGameValue G = -1 := by
  have restrict : G.submatrix I J = K := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have cert := value_of_certified_block (by decide) G I J
  dsimp only at cert
  rw [restrict] at cert
  specialize cert det_K left_K right_K
  rw [norm_K, inv_K] at cert
  refine (cert (fun j hj => ?_) (fun i hi => ?_)).1
  · fin_cases j
    · exact (hj ⟨0, rfl⟩).elim
    · exact (hj ⟨1, rfl⟩).elim
    all_goals norm_num [I, G, vecMul, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
  · fin_cases i
    · exact (hi ⟨0, rfl⟩).elim
    · exact (hi ⟨1, rfl⟩).elim
    norm_num [J, G, mulVec, dotProduct, Fin.sum_univ_two]

-- Invertibility by itself does not imply nonzero normalization or a fully supported saddle.
example : let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    A.det ≠ 0 ∧ (∑ i, ∑ j, A⁻¹ i j) = 0 ∧ matrixGameValue A = 0 := by
  intro A
  refine ⟨by norm_num [A, det_fin_two], ?_, ?_⟩
  · norm_num [A, Matrix.inv_def, Ring.inverse_eq_inv, det_fin_two, adjugate_fin_two, Fin.sum_univ_two]
  · apply (matrixGameValue_eq_of_certificate (StdSimplex.single 0) (StdSimplex.single 1) _ _).1
    · intro j; fin_cases j <;> norm_num [A, vecMul, dotProduct, Fin.sum_univ_two]
    · intro i; fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]

end MathlibExtTest.ShapleySnow
