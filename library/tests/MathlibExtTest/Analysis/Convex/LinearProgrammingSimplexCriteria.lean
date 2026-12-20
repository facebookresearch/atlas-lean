/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.LinearProgrammingSimplexCriteria
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Instances of the simplex optimality, unboundedness and pivot criteria, on programs with one
equation in two nonnegative variables, at bases whose matrix is the `1 × 1` identity, and a pivot
on a program with two equations in three nonnegative variables, from a basis whose matrix is the
`2 × 2` identity. -/

open Matrix Filter MathlibExt.Analysis.Convex.LPSimplex

namespace LinearProgrammingSimplexCriteriaTest

/-- A one-row matrix with entry `1` in a column has the identity as the submatrix of that
column. -/
theorem submatrix_eq_one {a : Matrix (Fin 1) (Fin 2) ℝ} {B : Fin 1 ↪ Fin 2} (h : a 0 (B 0) = 1) :
    a.submatrix id B = 1 := by
  ext i r
  fin_cases i
  fin_cases r
  simpa using h

/-- The basic solution of the basis of the first column. -/
theorem extend_castSuccEmb (v : Fin 1 → ℝ) :
    Function.extend Fin.castSuccEmb v 0 = ![v 0, 0] := by
  ext k
  fin_cases k
  · simpa using (Fin.castSuccEmb : Fin 1 ↪ Fin 2).injective.extend_apply v 0 0
  · simp

/-- The basic solution of the basis of the second column. -/
theorem extend_succEmb (v : Fin 1 → ℝ) : Function.extend (Fin.succEmb 1) v 0 = ![0, v 0] := by
  ext k
  fin_cases k
  · simp
  · simpa using (Fin.succEmb 1).injective.extend_apply v 0 0

/-- The basic solution of the basis of the first two of three columns. -/
theorem extend_castSuccEmb_three (v : Fin 2 → ℝ) :
    Function.extend (Fin.castSuccEmb : Fin 2 ↪ Fin 3) v 0 = ![v 0, v 1, 0] := by
  ext k
  fin_cases k
  · simpa using (Fin.castSuccEmb : Fin 2 ↪ Fin 3).injective.extend_apply v 0 0
  · simpa using (Fin.castSuccEmb : Fin 2 ↪ Fin 3).injective.extend_apply v 0 1
  · simp

/-- `(0, 1)` maximizes `x₀ + 2 x₁` subject to `x₀ + x₁ = 1` and `x ≥ 0`: at the basis of the
second column, the reduced cost of the first column is `1 - 2 < 0`. -/
example : IsMaxOn (fun x => ![1, 2] ⬝ᵥ x) {x | !![(1 : ℝ), 1] *ᵥ x = ![1] ∧ 0 ≤ x} ![0, 1] := by
  have hM : (!![(1 : ℝ), 1]).submatrix id (Fin.succEmb 1) = 1 := submatrix_eq_one (by simp)
  have h := simplex_optimality_unboundedness_improvement_criteria !![(1 : ℝ), 1] ![1] ![1, 2]
    (Fin.succEmb 1) (by rw [hM, det_one]; exact isUnit_one)
    (by rw [hM, inv_one, one_mulVec]; intro r; fin_cases r; simp)
  have hopt := (h.1 ?_).1.2
  · rwa [hM, inv_one, one_mulVec, extend_succEmb] at hopt
  · intro j hj
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ 0)) (Finset.mem_compl.1 hj)
    subst hj0
    simp [mulVec, dotProduct]

/-- `x₁` is unbounded above subject to `x₀ - x₁ = 1` and `x ≥ 0`: at the basis of the first
column, the second column has reduced cost `1 > 0` and coordinate `-1 ≤ 0`. -/
example : ¬BddAbove
    ((fun x => ![(0 : ℝ), 1] ⬝ᵥ x) '' {x | !![(1 : ℝ), -1] *ᵥ x = ![1] ∧ 0 ≤ x}) := by
  have hM : (!![(1 : ℝ), -1]).submatrix id Fin.castSuccEmb = 1 := submatrix_eq_one (by simp)
  have h := simplex_optimality_unboundedness_improvement_criteria !![(1 : ℝ), -1] ![1] ![0, 1]
    Fin.castSuccEmb (by rw [hM, det_one]; exact isUnit_one)
    (by rw [hM, inv_one, one_mulVec]; intro r; fin_cases r; simp)
  have h1 : (1 : Fin 2) ∈ (Finset.univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2))ᶜ := by
    simp [Finset.mem_compl]
  obtain ⟨hray, htend⟩ := h.2.1 1 h1 (by simp [mulVec, dotProduct])
    (by intro r; fin_cases r; simp [mulVec_diagonal])
  rintro ⟨C, hC⟩
  obtain ⟨t, ht, ht0⟩ := ((htend.eventually_gt_atTop C).and (eventually_ge_atTop 0)).exists
  exact absurd (hC ⟨_, (hray t ht0).1, rfl⟩) (not_le.2 ht)

/-- In the program of maximizing `x₀ + 2 x₁` subject to `x₀ + x₁ = 1` and `x ≥ 0`, the pivot of
the second column into the basis of the first column, with reduced cost `2 - 1 = 1` and step
`θ = 1`, gives the basis of the second column, at whose basic solution the objective is
`1 + 1 * 1 = 2`. -/
example : ∃ B' : Fin 1 ↪ Fin 2, B' 0 = 1 ∧
    ![(1 : ℝ), 2] ⬝ᵥ Function.extend B' ((!![(1 : ℝ), 1].submatrix id B')⁻¹ *ᵥ ![1]) 0 = 2 := by
  have hM : (!![(1 : ℝ), 1]).submatrix id Fin.castSuccEmb = 1 := submatrix_eq_one (by simp)
  have h := simplex_optimality_unboundedness_improvement_criteria !![(1 : ℝ), 1] ![1] ![1, 2]
    Fin.castSuccEmb (by rw [hM, det_one]; exact isUnit_one)
    (by rw [hM, inv_one, one_mulVec]; intro r; fin_cases r; simp)
  have h1 : (1 : Fin 2) ∈ (Finset.univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2))ᶜ := by
    simp [Finset.mem_compl]
  obtain ⟨B', hB'i, -, -, -, -, hval, -⟩ := h.2.2 1 h1 (by simp [mulVec, dotProduct])
    0 (by simp [mulVec_diagonal]) (fun k _ => by fin_cases k; exact le_rfl)
  refine ⟨B', hB'i, ?_⟩
  rw [hval, hM, inv_one, one_mulVec, extend_castSuccEmb]
  simp [mulVec, dotProduct]

/-- In the program of maximizing `x₀ + x₁ + 3 x₂` subject to `x₀ + x₂ = 1`, `x₁ + x₂ = 2` and
`x ≥ 0`, at the basis of the first two columns, the third column has reduced cost
`3 - (1 + 1) = 1` and coordinates `d = (1, 1)` in the basis. The ratio test picks the first
position, as `1 / 1 < 2 / 1`, with step `θ = 1`; the pivot gives the basis of the third and second
columns, at whose basic solution the objective is `3 + 1 * 1 = 4`. -/
example : ∃ B' : Fin 2 ↪ Fin 3, B' 0 = 2 ∧ B' 1 = 1 ∧
    ![(1 : ℝ), 1, 3] ⬝ᵥ
      Function.extend B' ((!![(1 : ℝ), 0, 1; 0, 1, 1].submatrix id B')⁻¹ *ᵥ ![1, 2]) 0 = 4 := by
  have hM : (!![(1 : ℝ), 0, 1; 0, 1, 1]).submatrix id (Fin.castSuccEmb : Fin 2 ↪ Fin 3) = 1 := by
    ext i r
    fin_cases i <;> fin_cases r <;> simp
  have h := simplex_optimality_unboundedness_improvement_criteria !![(1 : ℝ), 0, 1; 0, 1, 1]
    ![1, 2] ![1, 1, 3] Fin.castSuccEmb (by rw [hM, det_one]; exact isUnit_one)
    (by rw [hM, inv_one, one_mulVec]; intro r; fin_cases r <;> simp)
  have h2 : (2 : Fin 3) ∈ (Finset.univ.map (Fin.castSuccEmb : Fin 2 ↪ Fin 3))ᶜ := by
    simp [Finset.mem_compl]
  obtain ⟨B', hB'i, hB'k, -, -, -, hval, -⟩ := h.2.2 2 h2
    (by simp only [hM, transpose_one, inv_one, one_mulVec]
        norm_num [mulVec, dotProduct, Fin.sum_univ_two])
    0 (by simp only [hM, inv_one, one_mulVec]; simp)
    (fun k _ => by simp only [hM, inv_one, one_mulVec]; fin_cases k <;> simp)
  refine ⟨B', hB'i, hB'k 1 (by decide), ?_⟩
  simp only [hval, hM, transpose_one, inv_one, one_mulVec, extend_castSuccEmb_three]
  norm_num [mulVec, dotProduct, Fin.sum_univ_three]

end LinearProgrammingSimplexCriteriaTest
