/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.FstMostFrequentAllele
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Regression checks for the bounds on `F_ST` given the most frequent allele

Arrays attaining the bound in each of its three regimes, an array below it, identical
subpopulations with finitely and with infinitely many alleles, and values of the bound
function. -/

namespace DomainsTest.Biology.PopulationGenetics.FstMostFrequentAllele

open Domains.Biology.PopulationGenetics.FstMostFrequentAllele

/-! ### `1 < σ₁ < K`: two subpopulations and `σ₁ = 3/2`

The first subpopulation is fixed for allele `0`; the second has alleles `0` and `1` at
frequency `1/2`. This is the source's extremal array, and `F_ST` attains `B_2(3/2) = 1/3`. -/

private noncomputable def twoPops : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1 / 2, 1 / 2]]

private theorem twoPops_nonneg : ∀ k i, 0 ≤ twoPops k i := by
  intro k i; fin_cases k <;> fin_cases i <;> norm_num [twoPops]

private theorem twoPops_row : ∀ k, ∑' i, twoPops k i = 1 := by
  intro k; rw [tsum_fintype]; fin_cases k <;> norm_num [twoPops, Fin.sum_univ_two]

private theorem twoPops_max : ∀ i, ∑ k, twoPops k i ≤ ∑ k, twoPops k 0 := by
  intro i; fin_cases i <;> norm_num [twoPops, Fin.sum_univ_two]

private theorem twoPops_sum : ∑ k, twoPops k 0 = 3 / 2 := by
  norm_num [twoPops, Fin.sum_univ_two]

private theorem fst_twoPops : fst twoPops = 1 / 3 := by
  norm_num [fst, tsum_fintype, twoPops, Fin.sum_univ_two]

private theorem fstUpperBound_two_three_halves : fstUpperBound 2 (3 / 2) = 1 / 3 := by
  have hfl : ⌊(3 / 2 : ℝ)⌋ = 1 := by norm_num [Int.floor_eq_iff]
  have hfr : Int.fract (3 / 2 : ℝ) = 1 / 2 := by
    rw [Int.fract, hfl]; norm_num
  obtain ⟨-, -, -, -, hright, -⟩ :=
    fst_bounds_of_most_frequent_allele le_rfl twoPops_nonneg twoPops_row twoPops_max
  rw [hright (3 / 2) (by norm_num) (by norm_num) (by rw [hfr]; norm_num), hfl, hfr]
  norm_num

-- The bound is attained.
example : fst twoPops = fstUpperBound 2 (∑ k, twoPops k 0) := by
  rw [twoPops_sum, fst_twoPops, fstUpperBound_two_three_halves]

-- The theorem's bound at this array.
example : fst twoPops ≤ 1 / 3 := by
  obtain ⟨-, hub, -⟩ :=
    fst_bounds_of_most_frequent_allele le_rfl twoPops_nonneg twoPops_row twoPops_max
  have h := hub (by rw [twoPops_sum]; norm_num)
  rwa [twoPops_sum, fstUpperBound_two_three_halves] at h

/-! ### `0 < σ₁ < 1`: two subpopulations with private alleles

Each subpopulation has two private alleles at frequency `1/2`, so `σ₁ = 1/2`, `J = 2` and
`F_ST = B_2(1/2) = 1/3`. -/

private noncomputable def privatePops : Fin 2 → Fin 4 → ℝ :=
  ![![1 / 2, 1 / 2, 0, 0], ![0, 0, 1 / 2, 1 / 2]]

private theorem privatePops_nonneg : ∀ k i, 0 ≤ privatePops k i := by
  intro k i; fin_cases k <;> fin_cases i <;> norm_num [privatePops]

private theorem privatePops_row : ∀ k, ∑' i, privatePops k i = 1 := by
  intro k; rw [tsum_fintype]; fin_cases k <;> norm_num [privatePops, Fin.sum_univ_four]

private theorem privatePops_max : ∀ i, ∑ k, privatePops k i ≤ ∑ k, privatePops k 0 := by
  intro i; fin_cases i <;> norm_num [privatePops, Fin.sum_univ_two]

example : fst privatePops = 1 / 3 := by
  norm_num [fst, tsum_fintype, privatePops, Fin.sum_univ_two, Fin.sum_univ_four]

example : fstUpperBound 2 (1 / 2) = 1 / 3 := by
  have hc : ⌈(1 / (1 / 2) : ℝ)⌉ = 2 := by norm_num
  obtain ⟨-, -, -, hleft, -⟩ :=
    fst_bounds_of_most_frequent_allele le_rfl privatePops_nonneg privatePops_row privatePops_max
  rw [hleft (1 / 2) (by norm_num) (by norm_num), hc]
  norm_num

/-! ### Integer `σ₁`: three subpopulations, two of them fixed for allele `0`

The third subpopulation is fixed for allele `1`, so `σ₁ = 2` and `F_ST = 1`, the bound. -/

private noncomputable def fixedPops : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![1, 0], ![0, 1]]

private theorem fixedPops_nonneg : ∀ k i, 0 ≤ fixedPops k i := by
  intro k i; fin_cases k <;> fin_cases i <;> norm_num [fixedPops]

private theorem fixedPops_row : ∀ k, ∑' i, fixedPops k i = 1 := by
  intro k; rw [tsum_fintype]; fin_cases k <;> norm_num [fixedPops, Fin.sum_univ_two]

private theorem fixedPops_max : ∀ i, ∑ k, fixedPops k i ≤ ∑ k, fixedPops k 0 := by
  intro i; fin_cases i <;> norm_num [fixedPops, Fin.sum_univ_three]

example : fst fixedPops = 1 := by
  obtain ⟨-, -, -, -, -, -, -, heq⟩ :=
    fst_bounds_of_most_frequent_allele (by norm_num) fixedPops_nonneg fixedPops_row fixedPops_max
  have h := heq 2 (by norm_num) (by norm_num) (by norm_num [fixedPops, Fin.sum_univ_three])
  have hcard : (Finset.univ.filter fun k => fixedPops k 0 = 1).card = 2 := by
    rw [Finset.card_filter, Fin.sum_univ_three]
    norm_num [fixedPops]
  refine h.2 ⟨hcard, fun k hk => ⟨1, by decide, ?_⟩⟩
  fin_cases k <;> simp [fixedPops] at hk ⊢

-- If the third subpopulation is not fixed, `F_ST < 1`.
private noncomputable def mixedPops : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![1, 0, 0], ![0, 1 / 2, 1 / 2]]

example : fst mixedPops ≠ 1 := by
  have hnn : ∀ k i, 0 ≤ mixedPops k i := by
    intro k i; fin_cases k <;> fin_cases i <;> norm_num [mixedPops]
  have hrow : ∀ k, ∑' i, mixedPops k i = 1 := by
    intro k; rw [tsum_fintype]; fin_cases k <;> norm_num [mixedPops, Fin.sum_univ_three]
  have hmax : ∀ i, ∑ k, mixedPops k i ≤ ∑ k, mixedPops k 0 := by
    intro i; fin_cases i <;> norm_num [mixedPops, Fin.sum_univ_three]
  obtain ⟨-, -, -, -, -, -, -, heq⟩ :=
    fst_bounds_of_most_frequent_allele (by norm_num) hnn hrow hmax
  rw [Ne, heq 2 (by norm_num) (by norm_num) (by norm_num [mixedPops, Fin.sum_univ_three])]
  rintro ⟨-, h⟩
  obtain ⟨i, -, hi⟩ := h 2 (by norm_num [mixedPops])
  fin_cases i <;> norm_num [mixedPops] at hi

/-! ### The lower bound and the bound function -/

-- Identical subpopulations have `F_ST = 0`.
example : fst (fun (_ : Fin 3) (i : Fin 2) => if i = 0 then (2 / 3 : ℝ) else 1 / 3) = 0 := by
  have hnn : ∀ (k : Fin 3) (i : Fin 2), (0 : ℝ) ≤ if i = 0 then 2 / 3 else 1 / 3 := by
    intro k i; split_ifs <;> norm_num
  have hrow : ∀ k : Fin 3, ∑' i : Fin 2, (if i = 0 then (2 / 3 : ℝ) else 1 / 3) = 1 := by
    intro k; rw [tsum_fintype]; norm_num [Fin.sum_univ_two]
  have hmax : ∀ i : Fin 2, ∑ _k : Fin 3, (if i = 0 then (2 / 3 : ℝ) else 1 / 3) ≤
      ∑ _k : Fin 3, (if (0 : Fin 2) = 0 then (2 / 3 : ℝ) else 1 / 3) := by
    intro i; fin_cases i <;> norm_num
  obtain ⟨⟨-, hzero⟩, -⟩ := fst_bounds_of_most_frequent_allele (by norm_num) hnn hrow hmax
  exact hzero.2 fun _ _ => rfl

-- The bound equals `1` at `s = 2` but not at `s = 5/2`, for `K = 3`.
example : fstUpperBound 3 2 = 1 := by
  obtain ⟨-, -, hnat, -⟩ :=
    fst_bounds_of_most_frequent_allele (by norm_num) fixedPops_nonneg fixedPops_row fixedPops_max
  simpa using hnat 2

example : fstUpperBound 3 (5 / 2) ≠ 1 := by
  obtain ⟨-, -, -, -, -, -, hone, -⟩ :=
    fst_bounds_of_most_frequent_allele (by norm_num) fixedPops_nonneg fixedPops_row fixedPops_max
  rw [Ne, hone (5 / 2) ⟨by norm_num, by norm_num⟩]
  rintro ⟨m, -, hm, h⟩
  have h2 : (2 : ℝ) < m := by linarith
  have h3 : (m : ℝ) < 3 := by exact_mod_cast hm
  have : (2 : ℕ) < m := by exact_mod_cast h2
  have : m < 3 := by exact_mod_cast h3
  omega

/-! ### Infinitely many alleles -/

-- Two identical subpopulations with frequencies `2^{-(i+1)}` over the alleles `i : ℕ` have
-- `F_ST = 0`.
example : fst (fun (_ : Fin 2) (i : ℕ) => (1 / 2 : ℝ) ^ (i + 1)) = 0 := by
  have hnn : ∀ (_k : Fin 2) (i : ℕ), (0 : ℝ) ≤ (1 / 2) ^ (i + 1) := fun _ _ => by positivity
  have hrow : ∀ _k : Fin 2, ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = 1 := fun _ => by
    simp_rw [pow_succ, tsum_mul_right, tsum_geometric_two]
    norm_num
  have hmax : ∀ i : ℕ,
      ∑ _k : Fin 2, (1 / 2 : ℝ) ^ (i + 1) ≤ ∑ _k : Fin 2, (1 / 2 : ℝ) ^ (0 + 1) := fun i =>
    Finset.sum_le_sum fun _ _ => pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  obtain ⟨⟨-, hzero⟩, -⟩ := fst_bounds_of_most_frequent_allele le_rfl hnn hrow hmax
  exact hzero.2 fun _ _ => rfl

end DomainsTest.Biology.PopulationGenetics.FstMostFrequentAllele
