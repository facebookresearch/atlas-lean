/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.RegularGraphSpectralFloor

/-! # Equality on a complete graph and the negative mode of a four-cycle -/

namespace SimpleGraph.RegularSpectralFloorTests

open Matrix Finset Real

private abbrev K₂ : SimpleGraph (Fin 2) := ⊤

-- K₂ has degree one. The unique remaining eigenvalue has squared magnitude exactly one,
-- so the two sides d(n-d) and (n-1)L² agree at the actual spectral magnitude.
example : let μ := (K₂.isHermitian_adjMatrix ℝ).eigenvalues
    ∃ i j : Fin 2, i ≠ j ∧ μ i = 1 ∧ μ j ^ 2 = 1 := by
  intro μ
  have h := K₂.regular_adjMatrix_spectral_floor (d := 1) IsRegularOfDegree.top (by decide)
  obtain ⟨i, hi⟩ := h.2.1
  have he := (h.2.2 i hi).1
  norm_num only [Nat.cast_one] at hi
  change μ i = 1 at hi
  change ∑ j ∈ univ.erase i, μ j ^ 2 = _ at he
  have hcard : (univ.erase i).card = 1 := by simp
  obtain ⟨j, hj⟩ := card_eq_one.mp hcard
  have hmem : j ∈ univ.erase i := hj ▸ mem_singleton_self j
  refine ⟨i, j, (ne_of_mem_erase hmem).symm, hi, ?_⟩
  rw [hj, sum_singleton] at he
  exact he.trans (by norm_num)

private abbrev square : SimpleGraph (Fin 4) := fromRel fun i j ↦ i.val % 2 ≠ j.val % 2
private lemma square_reg : square.IsRegularOfDegree 2 := by intro i; fin_cases i <;> decide +kernel

private lemma square_apply (x : Fin 4 → ℝ) : square.adjMatrix ℝ *ᵥ x =
    ![x 1 + x 3, x 0 + x 2, x 1 + x 3, x 0 + x 2] := by
  funext i
  fin_cases i <;> simp +decide [mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply,
    square, fromRel_adj]

-- The four-cycle has a one-sided upper Rayleigh bound of zero on the mean-zero subspace;
-- nevertheless the alternating vector has eigenvalue -2 there, and the residual mass is four.
example : let A := square.adjMatrix ℝ
    let μ := (square.isHermitian_adjMatrix ℝ).eigenvalues
    (∀ x : Fin 4 → ℝ, ∑ i, x i = 0 → x ⬝ᵥ (A *ᵥ x) ≤ 0) ∧
      (∃ x : Fin 4 → ℝ, x ≠ 0 ∧ ∑ i, x i = 0 ∧ A *ᵥ x = (-2 : ℝ) • x) ∧
      ∃ j, μ j = 2 ∧ ∑ i ∈ univ.erase j, μ i ^ 2 = 4 := by
  intro A μ
  refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four] at hx
    change x ⬝ᵥ (square.adjMatrix ℝ *ᵥ x) ≤ 0
    rw [square_apply, dotProduct, Fin.sum_univ_four]
    change x 0 * (x 1 + x 3) + x 1 * (x 0 + x 2) + x 2 * (x 1 + x 3) +
      x 3 * (x 0 + x 2) ≤ 0
    rw [show x 3 = -(x 0 + x 1 + x 2) by linarith]
    nlinarith [sq_nonneg (x 0 + x 2)]
  · let x : Fin 4 → ℝ := ![1, -1, 1, -1]
    refine ⟨x, fun h ↦ one_ne_zero (congrFun h 0), by norm_num [x, Fin.sum_univ_four], ?_⟩
    change square.adjMatrix ℝ *ᵥ x = _
    rw [square_apply]
    funext i; fin_cases i <;> norm_num [x]
  · obtain ⟨_, ⟨j, hj⟩, h⟩ := square.regular_adjMatrix_spectral_floor square_reg (by decide)
    exact ⟨j, by simpa only [Nat.cast_ofNat] using hj, ((h j hj).1).trans (by norm_num)⟩

-- Two disjoint edges have a degree-one eigenvector of mean zero independent of the constants.
-- Discarding every occurrence of the degree would wrongly discard this mode too.
private abbrev matching : SimpleGraph (Fin 4) := fromRel fun i j ↦ i.val / 2 = j.val / 2

example : matching.IsRegularOfDegree 1 ∧ ∃ x : Fin 4 → ℝ, x ≠ 0 ∧ ∑ i, x i = 0 ∧
    matching.adjMatrix ℝ *ᵥ x = x := by
  refine ⟨fun i ↦ (by fin_cases i <;> decide +kernel), ?_⟩
  let x : Fin 4 → ℝ := ![1, 1, -1, -1]
  refine ⟨x, fun h ↦ one_ne_zero (congrFun h 0), by norm_num [x, Fin.sum_univ_four], ?_⟩
  funext i
  fin_cases i <;> simp +decide [mulVec, dotProduct, Fin.sum_univ_four, x, adjMatrix_apply,
    matching, fromRel_adj]

end SimpleGraph.RegularSpectralFloorTests
