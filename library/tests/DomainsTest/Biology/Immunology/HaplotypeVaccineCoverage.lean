/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Immunology.HaplotypeVaccineCoverage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the haplotype-based population coverage of a peptide vaccine.

Two loci with two alleles and one monomorphic locus: `A ∈ {A₀, A₁}`, `B ∈ {B₀, B₁}`, `C = {C₀}`,
and two candidate peptides, the first displayed by `A₀` and by `B₁`, the second by `C₀`, so that
an individual has one hit from `C₀`, one more if it carries `A₀` and one more if it carries `B₁`
(`hitCount_eq`).

Two populations with the same allele frequencies at every locus (`sum_A`, `sum_B`, and `sum_G`
and `sum_Gind` for the monomorphic locus `C`), one in complete linkage disequilibrium (`G`: the
haplotypes `A₀B₀C₀` and `A₁B₁C₀`, each of frequency `1/2`) and one in linkage equilibrium
(`Gind`: the four haplotypes, each of frequency `1/4`):

* ground truth from the definitions: for `G` the distribution `hitCountDist` is `1/2` at `2` and
  at `3`, and `0` at `1` and at `4`, and for `Gind` it is `9/16` at `3`, so the coverage at the
  display level `3` is `1/2` for `G` against `9/16` for `Gind`: the same allele frequencies give
  different coverage, which is why the source computes coverage from haplotype frequencies;
* the theorems on these data: the distribution is nonnegative and sums to `1`, the coverage is
  the tail of the distribution, and for the haplotype law `Gpmf` of `G` the distribution is the
  law of the hit count under the Hardy–Weinberg genotype law of two independent haplotypes;
* the alleles carried: three by the genotype of two `A₀B₀C₀` haplotypes and five by the one it
  forms with `A₁B₁C₀`, and six for a genotype heterozygous at three biallelic loci, so both
  bounds `three_le_card_union_haplotypeAlleles` and `card_union_haplotypeAlleles_le_six` are
  attained. -/

open Domains.Biology.Immunology.PeptideVaccineCoverage
open Domains.Biology.Immunology.HaplotypeVaccineCoverage
open MathlibExt.Biology.PopulationGenetics

namespace DomainsTest.Biology.Immunology.HaplotypeVaccineCoverage

/-- A haplotype of the two biallelic loci `A` and `B` and the monomorphic locus `C`. -/
abbrev Haplotype := Fin 2 × Fin 2 × Fin 1

/-- The immunogenicity model: the peptide `0` is displayed by `A₀` and by `B₁`, the peptide `1`
by `C₀`. -/
def displays : Fin 2 → Fin 2 ⊕ Fin 2 ⊕ Fin 1 → Bool :=
  ![Sum.elim ![true, false] (Sum.elim ![false, true] ![false]),
    Sum.elim ![false, false] (Sum.elim ![false, false] ![true])]

/-- The candidate peptide set of the vaccine. -/
def V : Finset (Fin 2) := {0, 1}

/-- A population in complete linkage disequilibrium: only the haplotypes `A₀B₀C₀` and `A₁B₁C₀`
occur, each with frequency `1/2`. -/
noncomputable def G : Haplotype → ℝ := fun h => if h.1 = h.2.1 then 1 / 2 else 0

/-- A population in linkage equilibrium with the same allele frequencies: each of the four
haplotypes has frequency `1/4`. -/
noncomputable def Gind : Haplotype → ℝ := fun _ => 1 / 4

/-! ### The two populations have the same allele frequencies -/

/-- Each allele of the locus `A` has frequency `1/2` in both populations. -/
theorem sum_A (i : Fin 2) :
    (∑ j, ∑ k, G (i, j, k)) = 1 / 2 ∧ (∑ j, ∑ k, Gind (i, j, k)) = 1 / 2 := by
  fin_cases i <;> norm_num [G, Gind, Fin.sum_univ_two, Fin.sum_univ_one]

/-- Each allele of the locus `B` has frequency `1/2` in both populations. -/
theorem sum_B (j : Fin 2) :
    (∑ i, ∑ k, G (i, j, k)) = 1 / 2 ∧ (∑ i, ∑ k, Gind (i, j, k)) = 1 / 2 := by
  fin_cases j <;> norm_num [G, Gind, Fin.sum_univ_two, Fin.sum_univ_one]

theorem G_nonneg (h : Haplotype) : 0 ≤ G h := by
  rw [G]; split <;> norm_num

theorem sum_G : ∑ h, G h = 1 := by
  norm_num [G, Fin.sum_univ_two, Fin.sum_univ_one, Fintype.sum_prod_type]

theorem Gind_nonneg (h : Haplotype) : 0 ≤ Gind h := by norm_num [Gind]

theorem sum_Gind : ∑ h, Gind h = 1 := by
  norm_num [Gind, Fin.sum_univ_two, Fin.sum_univ_one, Fintype.sum_prod_type]

/-! ### The alleles carried and the hit counts -/

/-- A genotype homozygous at every locus carries three distinct alleles. -/
example : (haplotypeAlleles ((0, 0, 0) : Haplotype) ∪
    haplotypeAlleles ((0, 0, 0) : Haplotype)).card = 3 := by decide

/-- A genotype heterozygous at `A` and at `B` and homozygous at `C` carries five. -/
example : (haplotypeAlleles ((0, 0, 0) : Haplotype) ∪
    haplotypeAlleles ((1, 1, 0) : Haplotype)).card = 5 := by decide

/-- With three biallelic loci, a genotype heterozygous at every locus carries six distinct
alleles, the upper bound of `card_union_haplotypeAlleles_le_six`. -/
example : (haplotypeAlleles ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2) ∪
    haplotypeAlleles ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2)).card = 6 := by decide

/-- The number of vaccine peptides each allele is predicted to display: one for `A₀`, none for
`A₁`, none for `B₀`, one for `B₁`, one for `C₀`. -/
theorem peptideHits_eq (a : Fin 2 ⊕ Fin 2 ⊕ Fin 1) :
    peptideHits displays V a = Sum.elim ![1, 0] (Sum.elim ![0, 1] ![1]) a := by
  decide +revert

/-- Each individual has one hit from `C₀`, one more if it carries `A₀`, and one more if it
carries `B₁`. -/
theorem hitCount_eq (g : Haplotype × Haplotype) :
    hitCount (peptideHits displays V) g =
      1 + (if g.1.1 = 0 ∨ g.2.1 = 0 then 1 else 0) +
        (if g.1.2.1 = 1 ∨ g.2.2.1 = 1 then 1 else 0) := by
  decide +revert

/-! ### Ground truth from the definitions -/

/-- Both homozygous genotypes of the linked population have two hits, and they have total
frequency `1/2`. -/
theorem hitCountDist_G_two : hitCountDist (peptideHits displays V) G 2 = 1 / 2 := by
  simp only [hitCountDist, hitCount_eq, Finset.sum_filter, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num [G]

/-- The two heterozygous genotypes carry `A₀` and `B₁`, so they have three hits, and total
frequency `1/2`. -/
theorem hitCountDist_G_three : hitCountDist (peptideHits displays V) G 3 = 1 / 2 := by
  simp only [hitCountDist, hitCount_eq, Finset.sum_filter, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num [G]

/-- No individual of the linked population has one hit, or four. -/
example : hitCountDist (peptideHits displays V) G 1 = 0 ∧
    hitCountDist (peptideHits displays V) G 4 = 0 := by
  constructor <;>
    simp only [hitCountDist, hitCount_eq, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_one] <;>
    norm_num [G]

/-- In linkage equilibrium, `9` of the `16` equally frequent genotypes carry both `A₀` and `B₁`,
so the frequency of three hits is `9/16` rather than `1/2`. -/
theorem hitCountDist_Gind_three : hitCountDist (peptideHits displays V) Gind 3 = 9 / 16 := by
  simp only [hitCountDist, hitCount_eq, Finset.sum_filter, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num [Gind]

/-! ### The coverage at a display level -/

/-- Every individual of the linked population has at least two hits. -/
example : populationCoverage haplotypeAlleles displays G V 2 = 1 := by
  simp only [populationCoverage, ← hitCount_peptideHits, hitCount_eq, Finset.sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num [G]

/-- Half of the linked population has at least three hits. -/
theorem populationCoverage_G_three : populationCoverage haplotypeAlleles displays G V 3 = 1 / 2 := by
  simp only [populationCoverage, ← hitCount_peptideHits, hitCount_eq, Finset.sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num [G]

/-- The same allele frequencies in linkage equilibrium give `9/16` at the same display level: the
coverage depends on the haplotype frequencies, not only on the allele frequencies. -/
theorem populationCoverage_Gind_three :
    populationCoverage haplotypeAlleles displays Gind V 3 = 9 / 16 := by
  simp only [populationCoverage, ← hitCount_peptideHits, hitCount_eq, Finset.sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num [Gind]

/-- Nobody has four hits, so the coverage vanishes at that display level. -/
example : populationCoverage haplotypeAlleles displays G V 4 = 0 := by
  simp only [populationCoverage, ← hitCount_peptideHits, hitCount_eq, Finset.sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num [G]

/-! ### The theorems on these data -/

/-- Equation (4) on the linked population: the coverage at the display level `3` is the tail of
the hit-count distribution from `3` on. -/
example : ∑' k : Set.Ici 3, hitCountDist (peptideHits displays V) G k = 1 / 2 :=
  (populationCoverage_eq_tsum_hitCountDist displays G V 3).symm.trans populationCoverage_G_three

/-- The coverage in linkage equilibrium is the tail of its own distribution. -/
example : ∑' k : Set.Ici 3, hitCountDist (peptideHits displays V) Gind k = 9 / 16 :=
  (populationCoverage_eq_tsum_hitCountDist displays Gind V 3).symm.trans
    populationCoverage_Gind_three

example (k : ℕ) : 0 ≤ hitCountDist (peptideHits displays V) G k :=
  hitCountDist_nonneg G_nonneg _ k

example : ∑' k, hitCountDist (peptideHits displays V) G k = 1 := tsum_hitCountDist sum_G _

example (k : ℕ) : 0 ≤ hitCountDist (peptideHits displays V) Gind k :=
  hitCountDist_nonneg Gind_nonneg _ k

example : ∑' k, hitCountDist (peptideHits displays V) Gind k = 1 := tsum_hitCountDist sum_Gind _

/-! ### The haplotype law of the linked population -/

/-- The linked population as a law on the haplotypes. -/
noncomputable def Gpmf : PMF Haplotype :=
  PMF.ofFintype (fun h => if h.1 = h.2.1 then 1 / 2 else 0) (by
    simp [Fintype.sum_prod_type]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

theorem toReal_Gpmf (h : Haplotype) : (Gpmf h).toReal = G h := by
  rw [Gpmf, PMF.ofFintype_apply, G]
  split <;> simp

/-- The hit-count distribution of the linked population is the law of the hit count under the
Hardy–Weinberg genotype law of two independently inherited haplotypes, so that law gives the same
frequency `1/2` of three hits. -/
example : ((HardyWeinberg.iidGenotype Gpmf).map (hitCount (peptideHits displays V)) 3).toReal =
    1 / 2 := by
  rw [← hitCountDist_eq_toReal_map_iidGenotype, funext toReal_Gpmf, hitCountDist_G_three]

/-- Equation (1) on these data: the genotype of two `A₀B₀C₀` haplotypes has frequency `1/4`. -/
example : (HardyWeinberg.iidGenotype Gpmf ((0, 0, 0), (0, 0, 0))).toReal = 1 / 4 := by
  rw [toReal_iidGenotype_apply, toReal_Gpmf]
  norm_num [G]

/-! ### The population as an offspring generation under random union of gametes -/

/-- Random union of the haplotypes of `Gpmf` gives a parental generation whose haplotype
frequencies are those of the linked population. -/
theorem toReal_gamete_iidGenotype_Gpmf (h : Haplotype) :
    (HardyWeinberg.gamete (HardyWeinberg.iidGenotype Gpmf) h).toReal = G h := by
  rw [HardyWeinberg.gamete_iidGenotype, toReal_Gpmf]

/-- Equations (1), (3) and (4) on the linked population, read off its offspring generation under
random union of gametes: the genotype of two `A₀B₀C₀` haplotypes has frequency `1/4`, half of the
individuals have three hits, and the tail of the distribution at the display level `3`, which is
the coverage there, is `1/2`. -/
example :
    (HardyWeinberg.offspring (HardyWeinberg.iidGenotype Gpmf) ((0, 0, 0), (0, 0, 0))).toReal =
        1 / 4 ∧
      ((HardyWeinberg.offspring (HardyWeinberg.iidGenotype Gpmf)).map
        (hitCount (peptideHits displays V)) 3).toReal = 1 / 2 ∧
      ∑' k : Set.Ici 3, hitCountDist (peptideHits displays V) G k = 1 / 2 := by
  obtain ⟨h₁, h₃, h₄⟩ :=
    offspring_hitCountDist_and_populationCoverage toReal_gamete_iidGenotype_Gpmf displays V 3
  refine ⟨?_, ?_, ?_⟩
  · rw [h₁]
    norm_num [G]
  · rw [h₃, hitCountDist_G_three]
  · rw [← h₄, populationCoverage_G_three]

end DomainsTest.Biology.Immunology.HaplotypeVaccineCoverage
