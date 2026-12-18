/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.KimNielsenOmega

/-!
# Tests for the Kim–Nielsen ω statistic

* `sample` holds ten haplotypes at three sites. At sites `0` and `1` the allele pairs
  `(true, true)`, `(true, false)`, `(false, true)`, `(false, false)` occur `4`, `3`, `2`, `1`
  times, so the gamete frequencies are `2/5`, `3/10`, `1/5`, `1/10`, `D = -1/50`, the frequencies
  of allele `true` are `7/10` at site `0` and `3/5` at site `1`, and `r² = 1/126`. Site `2` carries
  allele `true` only. The examples compute these four frequencies, the transposed entry
  `gameteFreq sample 1 0 (true, false) = 1/5`, `r² = 1/126` for sites `0` and `1`, `r² = 1` for
  site `0` with itself, `r² = 0` for sites `0` and `2`, two entries of `alleleMatrix sample`, and,
  through `rSq_eq_empiricalPearson_sq`, the squared `empiricalPearson` coefficient `1/126`.
* `r2a i j = 2 i + 7 j` and `r2b i j = 36 - 2 j - 7 i = r2a (4 - j) (4 - i)` are pair values on
  five sites. The examples compute the two sides of split `2`, `pairSum r2a {1, 3, 4} = 87`,
  the same-side sum `98` and the straddling sum `132` of `r2a` at split `2`, the values
  `ω = 49/44` and `ω = 71/106` of `r2a` at splits `2` and `3`, the values `71/106` and `49/44` of
  `r2b` at the same splits, and `ω_max = 49/44` for both, attained at split `2` for `r2a` and at
  split `3` for `r2b`. The constant pair value `3/7` gives `ω = 1` at split `2`.
* On six sites the same-side and straddling pair counts differ between the splits (`7` and `8` at
  split `2`, `6` and `9` at split `3`), and the constant pair value `3/7` gives `ω = 1` at both.
  Split `5` of five sites puts every site on the left.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.KimNielsenOmega

open Finset Domains.Biology.PopulationGenetics.KimNielsenOmega
open MathlibExt.Biology.PopulationGenetics.Linkage (linkageDiseq alleleFreqFst alleleFreqSnd)
open MathlibExt.Probability.Statistics.CentralizedConcordance (empiricalPearson)

/-! ### Sample `r²` -/

/-- Ten haplotypes at three sites; row `k` lists the alleles of haplotype `k` at sites `0, 1, 2`. -/
def sample : Fin 10 → Fin 3 → Bool :=
  ![![true, true, true], ![false, true, true], ![true, false, true], ![true, true, true],
    ![false, false, true], ![true, false, true], ![true, true, true], ![false, true, true],
    ![true, false, true], ![true, true, true]]

-- The four gamete frequencies of sites `0` and `1`.
example : gameteFreq sample 0 1 (true, true) = 2 / 5 ∧
    gameteFreq sample 0 1 (true, false) = 3 / 10 ∧ gameteFreq sample 0 1 (false, true) = 1 / 5 ∧
    gameteFreq sample 0 1 (false, false) = 1 / 10 := by
  simp only [gameteFreq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [sample]

-- With the sites exchanged, `(true, false)` counts the haplotypes `(false, true)` above.
example : gameteFreq sample 1 0 (true, false) = 1 / 5 := by
  simp only [gameteFreq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [sample]

-- `r² = (1/50)² / ((7/10) (3/10) (3/5) (2/5)) = 1/126`.
example : rSq sample 0 1 = 1 / 126 := by
  simp only [rSq, gameteFreq, Fin.sum_univ_succ, Fin.sum_univ_zero, linkageDiseq, alleleFreqFst,
    alleleFreqSnd, Fintype.sum_bool]
  norm_num [sample]

-- Site `0` carries both alleles, so its `r²` with itself is `1`.
example : rSq sample 0 0 = 1 := by
  simp only [rSq, gameteFreq, Fin.sum_univ_succ, Fin.sum_univ_zero, linkageDiseq, alleleFreqFst,
    alleleFreqSnd, Fintype.sum_bool]
  norm_num [sample]

-- Site `2` carries one allele only, so its `r²` with site `0` is `0`.
example : rSq sample 0 2 = 0 := by
  simp only [rSq, gameteFreq, Fin.sum_univ_succ, Fin.sum_univ_zero, linkageDiseq, alleleFreqFst,
    alleleFreqSnd, Fintype.sum_bool]
  norm_num [sample]

-- Haplotype `2` carries `true` at site `0` and `false` at site `1`.
example : alleleMatrix sample 0 2 = 1 ∧ alleleMatrix sample 1 2 = 0 := by
  norm_num [alleleMatrix, sample]

-- The squared sample correlation of the allele indicators of sites `0` and `1`.
example : empiricalPearson (alleleMatrix sample) 0 1 ^ 2 = 1 / 126 := by
  rw [← rSq_eq_empiricalPearson_sq]
  simp only [rSq, gameteFreq, Fin.sum_univ_succ, Fin.sum_univ_zero, linkageDiseq, alleleFreqFst,
    alleleFreqSnd, Fintype.sum_bool]
  norm_num [sample]

/-! ### The ω statistic -/

/-- Pair values `r2a i j = 2 i + 7 j` on five sites. -/
noncomputable def r2a (i j : Fin 5) : ℝ := 2 * (i : ℝ) + 7 * (j : ℝ)

/-- Pair values `r2b i j = 36 - 2 j - 7 i = r2a (4 - j) (4 - i)` on five sites. -/
noncomputable def r2b (i j : Fin 5) : ℝ := 36 - 2 * (j : ℝ) - 7 * (i : ℝ)

example : leftSites 5 2 = {0, 1} ∧ rightSites 5 2 = {2, 3, 4} := by decide

-- `r2a 1 3 + r2a 1 4 + r2a 3 4 = 23 + 30 + 34`.
example : pairSum r2a {1, 3, 4} = 87 := by
  simp [pairSum, r2a, Finset.sum_filter]
  norm_num

example : withinSum r2a 2 = 98 ∧ acrossSum r2a 2 = 132 := by
  have hL : leftSites 5 2 = {0, 1} := by decide
  have hR : rightSites 5 2 = {2, 3, 4} := by decide
  simp [withinSum, acrossSum, pairSum, hL, hR, r2a, Finset.sum_filter]
  norm_num

-- `ω = (98 / 4) / (132 / 6)` at split `2` and `(71 / 4) / (159 / 6)` at split `3`.
private theorem omega_r2a : omega r2a 2 = 49 / 44 ∧ omega r2a 3 = 71 / 106 := by
  have h2 : leftSites 5 2 = {0, 1} ∧ rightSites 5 2 = {2, 3, 4} := by decide
  have h3 : leftSites 5 3 = {0, 1, 2} ∧ rightSites 5 3 = {3, 4} := by decide
  refine ⟨?_, ?_⟩ <;>
    simp [omega, withinSum, acrossSum, pairSum, h2, h3, r2a, Finset.sum_filter] <;>
    norm_num

private theorem omega_r2b : omega r2b 2 = 71 / 106 ∧ omega r2b 3 = 49 / 44 := by
  have h2 : leftSites 5 2 = {0, 1} ∧ rightSites 5 2 = {2, 3, 4} := by decide
  have h3 : leftSites 5 3 = {0, 1, 2} ∧ rightSites 5 3 = {3, 4} := by decide
  refine ⟨?_, ?_⟩ <;>
    simp [omega, withinSum, acrossSum, pairSum, h2, h3, r2b, Finset.filter_insert,
      Finset.filter_singleton] <;>
    norm_num

example : omega r2a 2 = 49 / 44 ∧ omega r2a 3 = 71 / 106 := omega_r2a

example : omega r2b 2 = 71 / 106 ∧ omega r2b 3 = 49 / 44 := omega_r2b

private theorem le_omegaMax_of_mem {S : ℕ} (r2 : Fin S → Fin S → ℝ) {ℓ : ℕ}
    (hℓ : ℓ ∈ Icc 2 (S - 2)) : omega r2 ℓ ≤ omegaMax r2 :=
  le_ciSup (f := fun ℓ : Icc 2 (S - 2) => omega r2 ℓ) (Set.finite_range _).bddAbove ⟨ℓ, hℓ⟩

-- On five sites the admissible splits are `2` and `3`.
private theorem omegaMax_five {r2 : Fin 5 → Fin 5 → ℝ} {v : ℝ} (h2 : omega r2 2 ≤ v)
    (h3 : omega r2 3 ≤ v) (hv : omega r2 2 = v ∨ omega r2 3 = v) : omegaMax r2 = v := by
  have : Nonempty (Icc 2 (5 - 2)) := ⟨⟨2, by decide⟩⟩
  apply le_antisymm
  · refine ciSup_le fun ℓ => ?_
    obtain ⟨ℓ, hℓ⟩ := ℓ
    have : ℓ = 2 ∨ ℓ = 3 := by simp only [mem_Icc] at hℓ; omega
    rcases this with rfl | rfl
    · exact h2
    · exact h3
  · rcases hv with hv | hv
    · exact hv ▸ le_omegaMax_of_mem r2 (by decide)
    · exact hv ▸ le_omegaMax_of_mem r2 (by decide)

-- The maximum `49/44` is attained at split `2`.
example : omegaMax r2a = 49 / 44 := by
  obtain ⟨h2, h3⟩ := omega_r2a
  have h3' : omega r2a 3 ≤ 49 / 44 := by rw [h3]; norm_num
  exact omegaMax_five (v := 49 / 44) h2.le h3' (Or.inl h2)

-- The maximum `49/44` is attained at split `3`.
example : omegaMax r2b = 49 / 44 := by
  obtain ⟨h2, h3⟩ := omega_r2b
  have h2' : omega r2b 2 ≤ 49 / 44 := by rw [h2]; norm_num
  exact omegaMax_five (v := 49 / 44) h2' h3.le (Or.inr h3)

-- A constant pair value gives equal means on both sides of the split.
example : omega (fun _ _ => (3 / 7 : ℝ)) (S := 5) 2 = 1 := by
  have hL : leftSites 5 2 = {0, 1} := by decide
  have hR : rightSites 5 2 = {2, 3, 4} := by decide
  simp [omega, withinSum, acrossSum, pairSum, hL, hR, Finset.filter_insert,
    Finset.filter_singleton]
  norm_num

-- On six sites the same-side and straddling pair counts differ between splits: `7` and `8` at split
-- `2`, `6` and `9` at split `3`.
example : omega (fun _ _ => (3 / 7 : ℝ)) (S := 6) 2 = 1 ∧
    omega (fun _ _ => (3 / 7 : ℝ)) (S := 6) 3 = 1 := by
  have hL2 : leftSites 6 2 = {0, 1} := by decide
  have hR2 : rightSites 6 2 = {2, 3, 4, 5} := by decide
  have hL3 : leftSites 6 3 = {0, 1, 2} := by decide
  have hR3 : rightSites 6 3 = {3, 4, 5} := by decide
  refine ⟨?_, ?_⟩ <;>
    simp [omega, withinSum, acrossSum, pairSum, hL2, hR2, hL3, hR3, Finset.filter_insert,
      Finset.filter_singleton, Nat.choose_two_right] <;>
    norm_num

-- Split `S` puts every site on the left.
example : leftSites 5 5 = Finset.univ := by decide

end DomainsTest.Biology.PopulationGenetics.KimNielsenOmega
