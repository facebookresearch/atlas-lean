/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.IndexOfAssociation

/-! # The standardized index of association on small samples -/

open Domains.Biology.PopulationGenetics.IndexOfAssociation Finset
  MathlibExt.Probability.FiniteProbability

-- A sum over the unordered pairs of distinct isolates, written out over the ordered pairs `a < b`.
private theorem sum_pairs {n : ℕ} (f : IsolatePair n → ℝ) :
    ∑ z, f z = ∑ p ∈ (univ : Finset (Fin n)).offDiag with p.1 < p.2,
      if h : ¬s(p.1, p.2).IsDiag then f ⟨s(p.1, p.2), h⟩ else 0 := by
  rw [← sum_isolatePair n (fun w ↦ if h : ¬w.IsDiag then f ⟨w, h⟩ else 0)]
  exact sum_congr rfl fun z _ ↦ by simp [z.2]

private theorem pairs_three : (univ : Finset (Fin 3)).offDiag.filter (fun p ↦ p.1 < p.2) =
    {(0, 1), (0, 2), (1, 2)} := by
  decide

private theorem pairs_four : (univ : Finset (Fin 4)).offDiag.filter (fun p ↦ p.1 < p.2) =
    {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
  decide

-- Three isolates form `3` pairs, four form `6`.
private theorem card_three_four :
    Fintype.card (IsolatePair 3) = 3 ∧ Fintype.card (IsolatePair 4) = 6 := by
  simp only [card_isolatePair]
  decide

/-! ### A clonal sample: complete linkage disequilibrium -/

-- Two isolates carry the haplotype `(true, true)`, the third `(false, false)`.
private def clonal : Fin 3 → Fin 2 → Bool := ![![true, true], ![true, true], ![false, false]]

private theorem geneDiversity_clonal (j : Fin 2) : geneDiversity clonal j = 2 / 3 := by
  have ha : alleles clonal j = {true, false} := by fin_cases j <;> decide
  have h1 : #{a | clonal a j = true} = 2 := by fin_cases j <;> decide
  have h2 : #{a | clonal a j = false} = 1 := by fin_cases j <;> decide
  rw [geneDiversity_eq, ha, sum_pair (by decide), h1, h2]
  norm_num

private theorem expectedMismatchVariance_clonal : expectedMismatchVariance clonal = 4 / 9 := by
  simp only [expectedMismatchVariance, geneDiversity_clonal, Fin.sum_univ_two]
  norm_num

-- The pairs differ at `0`, `2` and `2` loci: mean `4 / 3`, variance `8 / 9` with divisor `3`.
private theorem mismatchVariance_clonal : mismatchVariance clonal = 8 / 9 := by
  have hmean : sampleMean (fun z ↦ (mismatchCount clonal z : ℝ)) = 4 / 3 := by
    rw [sampleMean_eq_sum_div, card_isolatePair, sum_pairs, pairs_three]
    simp only [mismatchCount_eq_sum]
    simp [clonal, Fin.sum_univ_two]
    norm_num
  rw [mismatchVariance, sampleVar, hmean, card_isolatePair, sum_pairs, pairs_three]
  simp only [mismatchCount_eq_sum]
  simp [clonal, Fin.sum_univ_two]
  norm_num

-- Complete association of the alleles at the two loci gives `I_A^S = 1`.
private theorem standardizedIndexOfAssociation_clonal :
    standardizedIndexOfAssociation clonal = 1 := by
  rw [standardizedIndexOfAssociation, mismatchVariance_clonal, expectedMismatchVariance_clonal]
  norm_num

-- `V_e ≠ 0` here, so the average of `I_A^S` over the `(3!) ^ 2` permutations is `0`.
private theorem permutation_mean_clonal :
    (∑ σ : Fin 2 → Equiv.Perm (Fin 3), standardizedIndexOfAssociation (permuteAlleles clonal σ)) /
      (Nat.factorial 3 : ℝ) ^ 2 = 0 :=
  (mismatchVariance_permutation_mean clonal).2.2.2 (by
    rw [expectedMismatchVariance_clonal]
    norm_num)

/-! ### A balanced sample: each of the four haplotypes once -/

private def balanced : Fin 4 → Fin 2 → Bool :=
  ![![true, true], ![true, false], ![false, true], ![false, false]]

private theorem geneDiversity_balanced (j : Fin 2) : geneDiversity balanced j = 2 / 3 := by
  have ha : alleles balanced j = {true, false} := by fin_cases j <;> decide
  have h1 : #{a | balanced a j = true} = 2 := by fin_cases j <;> decide
  have h2 : #{a | balanced a j = false} = 2 := by fin_cases j <;> decide
  rw [geneDiversity_eq, ha, sum_pair (by decide), h1, h2]
  norm_num

private theorem choose_four_two : Nat.choose 4 2 = 6 := by decide

-- Two of the six pairs differ at both loci, so `Cov(D_0, D_1) = 1 / 3 - 4 / 9 < 0`.
private theorem mismatchCovariance_balanced : mismatchCovariance balanced 0 1 = -1 / 9 := by
  have h : sampleMean (fun z ↦ locusMismatch balanced 0 z * locusMismatch balanced 1 z) =
      1 / 3 := by
    rw [sampleMean_eq_sum_div, card_isolatePair, choose_four_two, sum_pairs, pairs_four]
    simp [balanced]
    norm_num
  rw [mismatchCovariance_eq, h, geneDiversity_balanced, geneDiversity_balanced]
  norm_num

-- The pairs differ at `1, 1, 2, 2, 1, 1` loci: `V_D = 2 / 9 < V_e = 4 / 9`, so `I_A^S = -1 / 2`.
private theorem standardizedIndexOfAssociation_balanced :
    standardizedIndexOfAssociation balanced = -1 / 2 := by
  have hVe : expectedMismatchVariance balanced = 4 / 9 := by
    simp only [expectedMismatchVariance, geneDiversity_balanced, Fin.sum_univ_two]
    norm_num
  have hmean : sampleMean (fun z ↦ (mismatchCount balanced z : ℝ)) = 4 / 3 := by
    rw [sampleMean_eq_sum_div, card_isolatePair, choose_four_two, sum_pairs, pairs_four]
    simp only [mismatchCount_eq_sum]
    simp [balanced, Fin.sum_univ_two]
    norm_num
  have hVD : mismatchVariance balanced = 2 / 9 := by
    rw [mismatchVariance, sampleVar, hmean, card_isolatePair, choose_four_two, sum_pairs,
      pairs_four]
    simp only [mismatchCount_eq_sum]
    simp [balanced, Fin.sum_univ_two]
    norm_num
  rw [standardizedIndexOfAssociation, hVD, hVe]
  norm_num

/-! ### Degenerate samples -/

-- A monomorphic sample has `h_j = 0`, so `V_e = 0` and the formula gives `-1 / (l - 1) = -1`.
private theorem standardizedIndexOfAssociation_monomorphic :
    standardizedIndexOfAssociation (fun (_ : Fin 3) (_ : Fin 2) ↦ true) = -1 := by
  have h : ∀ j : Fin 2, geneDiversity (fun (_ : Fin 3) (_ : Fin 2) ↦ true) j = 0 := by
    intro j
    have ha : alleles (fun (_ : Fin 3) (_ : Fin 2) ↦ true) j = {true} := by
      fin_cases j <;> decide
    rw [geneDiversity_eq, ha, sum_singleton]
    norm_num
  rw [standardizedIndexOfAssociation_of_expectedMismatchVariance_eq_zero]
  · norm_num
  · simp [expectedMismatchVariance, h]

-- Two isolates form a single pair, whose mismatch count has variance `0` with divisor `M = 1`.
private theorem mismatchVariance_two (x : Fin 2 → Fin 3 → Bool) : mismatchVariance x = 0 := by
  have hs : (univ : Finset (Fin 2)).offDiag.filter (fun p ↦ p.1 < p.2) = {(0, 1)} := by decide
  rw [mismatchVariance, sampleVar, sampleMean_eq_sum_div, card_isolatePair, sum_pairs, sum_pairs,
    hs]
  simp
