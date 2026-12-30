/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Immunology.PeptideVaccineCoverage
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Haplotype-based population coverage of a peptide vaccine

A peptide vaccine is scored on how many of its peptides a random individual of a target
population is predicted to display. Because the classical HLA loci are in strong linkage
disequilibrium, Liu et al. (2020) describe an individual by a pair of three-locus haplotypes
drawn from measured haplotype frequencies, rather than by alleles drawn independently at each
locus, and this file states their equations (1)–(4).

A haplotype is a triple `h : A × B × C`, one allele at each of the three loci, and carries the
three alleles `haplotypeAlleles h` of the disjoint union `A ⊕ B ⊕ C`. An individual is an ordered
pair `g` of haplotypes, of frequency `G g.1 * G g.2` for a haplotype frequency function `G`:
the two inherited haplotypes are independent (equation (1)). Writing `e a` for the number of
vaccine peptides the allele `a` is predicted to display, the individual's hit count is

  `hitCount e g = ∑ a ∈ haplotypeAlleles g.1 ∪ haplotypeAlleles g.2, e a`  (equation (2)),

the sum of `e` over the distinct alleles `g` carries, and

  `hitCountDist e G k = ∑ g with hitCount e g = k, G g.1 * G g.2`  (equation (3))

is the frequency of the individuals with exactly `k` hits. The coverage of the peptide set at a
required display level `N` is the tail `∑_{k ≥ N} hitCountDist e G k` of that distribution
(equation (4)).

## Conventions

* Each locus has its own allele type, finite and with decidable equality, so that the alleles an
  individual carries form a finite set and the sums over the genotypes of the population are
  finite sums. An allele of one locus is then never an allele of another, and an individual
  carries one allele at each locus homozygous in it and two at each heterozygous locus
  (`card_union_haplotypeAlleles`), hence between three and six distinct alleles
  (`three_le_card_union_haplotypeAlleles`, `card_union_haplotypeAlleles_le_six`).
  `A = Fin M_A`, `B = Fin M_B` and `C = Fin M_C` give the source's `M_A`, `M_B` and `M_C` alleles
  at the three loci.
* An individual is an ordered pair of haplotypes `g : (A × B × C) × (A × B × C)` of weight
  `G g.1 * G g.2`. The two orders of a pair of haplotypes have the same weight (`mul_comm`) and
  the same hit count (`hitCount_swap`), so the genotype of two different haplotypes carries twice
  the product of their frequencies and a homozygous genotype the square of its own, as random
  union of haplotypes gives them. For a haplotype law `G`, these weights are the masses of the
  Hardy–Weinberg genotype law of a population whose alleles are the haplotypes
  (`toReal_iidGenotype_apply`), under which the hit count has the distribution below
  (`hitCountDist_eq_toReal_map_iidGenotype`).
* `e a` is the number of vaccine peptides the allele `a` is predicted to display: for a candidate
  set `V` and a prediction `displays`, it is `peptideHits displays V a`, by that definition. The
  hit count of an individual is then its number of distinct (peptide, carried allele) pairs
  (`hitCount_peptideHits`).
* The definitions ask nothing of `G`; each result assumes what it uses, nonnegative frequencies or
  frequencies summing to `1`.
* The coverage is a prediction, conditional on the binding prediction behind `e` and on the
  estimated haplotype frequencies, not an observed immune response.

## Main definitions

* `haplotypeAlleles h`: the three alleles of the haplotype `h`, one at each locus
  (`card_haplotypeAlleles`).
* `peptideHits displays V a`: the number of peptides of `V` that the allele `a` is predicted to
  display, the source's `e a`.
* `hitCount e g`: the number of peptide–HLA hits of the individual `g`, equation (2).
* `hitCountDist e G k`: the frequency of the individuals with exactly `k` hits, equation (3).

## Main results

* `toReal_iidGenotype_apply`: the masses of the genotype law of two independent haplotypes of a
  law `G`, `MathlibExt.Biology.PopulationGenetics.HardyWeinberg.iidGenotype`, which
  `HardyWeinberg.offspring_eq_iidGenotype` identifies with the offspring law under random union
  of gametes, are the products of equation (1).
* `hitCountDist_eq_toReal_map_iidGenotype`: for a haplotype law `G`, the hit-count distribution
  is the law of `hitCount e` under that genotype law.
* `offspring_hitCountDist_and_populationCoverage`: for a parental generation whose haplotype
  frequencies are `G`, the offspring genotype law under random union of gametes gives the
  individual `g` the frequency `G g.1 * G g.2` of equation (1), the hit count has the
  distribution of equation (3) under it, and the coverage is that distribution's tail.
* `populationCoverage_eq_tsum_hitCountDist`: equation (4), the coverage at the display level `N`
  is the tail `∑_{k ≥ N}` of the hit-count distribution. The coverage is
  `Domains.Biology.Immunology.PeptideVaccineCoverage.populationCoverage` of the three-locus
  haplotypes.
* `hitCountDist_nonneg` and `tsum_hitCountDist`: for nonnegative haplotype frequencies summing to
  `1`, the hit-count distribution is a probability distribution on `ℕ`.
* `hitCount_peptideHits`: the hit count of equation (2) counts the distinct pairs of a peptide of
  `V` and a carried allele predicted to display it.
* `card_union_haplotypeAlleles`: an individual carries one allele at each locus homozygous in it
  and two at each heterozygous locus, hence between three and six distinct alleles
  (`three_le_card_union_haplotypeAlleles`, `card_union_haplotypeAlleles_le_six`).

## References

* G. Liu, B. Carter, T. Bricken, S. Jain, M. Viard, M. Carrington, D. K. Gifford, "Computationally
  optimized SARS-CoV-2 MHC class I and II vaccine formulations predicted to target human haplotype
  distributions", *Cell Systems* 11 (2020), 131–144,
  <https://doi.org/10.1016/j.cels.2020.06.009>: STAR Methods, "EvalVax-Robust considers linkage
  disequilibrium of HLA genes", equations (1)–(4).
* G. H. Hardy, *Mendelian proportions in a mixed population*, Science 28 (1908), 49–50, for the
  genotype frequencies of equation (1) under random union of gametes.
-/

@[expose] public section

namespace Domains.Biology.Immunology.HaplotypeVaccineCoverage

open Domains.Biology.Immunology.PeptideVaccineCoverage
open MathlibExt.Biology.PopulationGenetics

variable {Peptide A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]
  {e : A ⊕ B ⊕ C → ℕ} {g : (A × B × C) × (A × B × C)}

/-! ### The alleles of a haplotype and the hit count of an individual -/

-- The three alleles of the haplotype `h`, one at each of the three loci, as elements of the
-- disjoint union of the three loci's allele types; they are three distinct alleles
-- (`card_haplotypeAlleles`).
def haplotypeAlleles (h : A × B × C) : Finset (A ⊕ B ⊕ C) :=
  {Sum.inl h.1, Sum.inr (Sum.inl h.2.1), Sum.inr (Sum.inr h.2.2)}

-- A haplotype carries one allele at each locus, and alleles of different loci lie in different
-- summands, so it carries three distinct alleles.
theorem card_haplotypeAlleles (h : A × B × C) : (haplotypeAlleles h).card = 3 := by
  rw [haplotypeAlleles, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

-- The number of distinct alleles an individual carries: one at each locus homozygous in it and
-- two at each heterozygous locus.
theorem card_union_haplotypeAlleles (g : (A × B × C) × (A × B × C)) :
    (haplotypeAlleles g.1 ∪ haplotypeAlleles g.2).card =
      (if g.1.1 = g.2.1 then 1 else 2) + (if g.1.2.1 = g.2.2.1 then 1 else 2) +
        (if g.1.2.2 = g.2.2.2 then 1 else 2) := by
  obtain ⟨⟨a₁, b₁, c₁⟩, a₂, b₂, c₂⟩ := g
  simp only [haplotypeAlleles]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;> subst_eqs <;>
    simp_all [Finset.card_insert_of_notMem, Ne.symm]

-- An individual carries at least three distinct alleles, one at each locus.
theorem three_le_card_union_haplotypeAlleles :
    3 ≤ (haplotypeAlleles g.1 ∪ haplotypeAlleles g.2).card := by
  rw [card_union_haplotypeAlleles]
  split_ifs <;> omega

-- An individual carries at most six distinct alleles, two at each locus.
theorem card_union_haplotypeAlleles_le_six :
    (haplotypeAlleles g.1 ∪ haplotypeAlleles g.2).card ≤ 6 := by
  rw [card_union_haplotypeAlleles]
  split_ifs <;> omega

-- The source's `e a`: the number of peptides of the candidate set `V` that the allele `a` is
-- predicted to display.
def peptideHits (displays : Peptide → A ⊕ B ⊕ C → Bool) (V : Finset Peptide)
    (a : A ⊕ B ⊕ C) : ℕ :=
  (V.filter fun p => displays p a).card

-- The number of peptide–HLA hits of the individual `g` (equation (2)): the sum of `e` over the
-- distinct alleles that the two haplotypes of `g` carry.
def hitCount (e : A ⊕ B ⊕ C → ℕ) (g : (A × B × C) × (A × B × C)) : ℕ :=
  ∑ a ∈ haplotypeAlleles g.1 ∪ haplotypeAlleles g.2, e a

-- The two orders of a pair of haplotypes are one genotype, which carries the alleles of both,
-- so they have the same hit count.
theorem hitCount_swap (e : A ⊕ B ⊕ C → ℕ) (g : (A × B × C) × (A × B × C)) :
    hitCount e (g.2, g.1) = hitCount e g := by
  rw [hitCount, hitCount, Finset.union_comm]

-- With `e = peptideHits displays V`, the hit count of equation (2) is the number of distinct
-- pairs of a peptide of `V` and an allele carried by `g` that is predicted to display it, the
-- count that `PeptideVaccineCoverage.populationCoverage` thresholds.
theorem hitCount_peptideHits (displays : Peptide → A ⊕ B ⊕ C → Bool) (V : Finset Peptide)
    (g : (A × B × C) × (A × B × C)) :
    hitCount (peptideHits displays V) g =
      ((V ×ˢ (haplotypeAlleles g.1 ∪ haplotypeAlleles g.2)).filter
        fun pa => displays pa.1 pa.2).card := by
  simp only [hitCount, peptideHits, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_comm

variable [Fintype A] [Fintype B] [Fintype C] {G : A × B × C → ℝ} {k : ℕ}

/-! ### The distribution of the hit count, and the coverage as its tail -/

/-- The **distribution of the per-individual number of peptide–HLA hits** of a vaccine peptide set
in a population described by its HLA haplotype frequencies (Liu et al., 2020, equations (1)–(3)):
for three finite allele types `A`, `B`, `C` with decidable equality, one per locus, a haplotype
frequency function `G` on the three-locus haplotypes `A × B × C`, and `e a` hits for each allele
`a` of the three loci,

  `P(n = k) = ∑ g with hitCount e g = k, G g.1 * G g.2`,

the frequency of the individuals with exactly `k` hits.

An individual is an ordered pair `g` of haplotypes of weight `G g.1 * G g.2`, the two inherited
haplotypes being independent; for a haplotype law `G` these weights are the masses of the
Hardy–Weinberg genotype law of a population whose alleles are the haplotypes
(`toReal_iidGenotype_apply`), and the distribution is the law of the hit count under that law
(`hitCountDist_eq_toReal_map_iidGenotype`).
The hit count `hitCount e g` adds `e a` over the distinct alleles that `g` carries, one at each
locus homozygous in `g` and two at each heterozygous locus (`card_union_haplotypeAlleles`), so
between three and six of them (`three_le_card_union_haplotypeAlleles`,
`card_union_haplotypeAlleles_le_six`); with `e = peptideHits displays V`, which counts the
peptides of `V` the allele is predicted to display, the hit count of an individual is its number
of distinct (peptide, carried allele) pairs (`hitCount_peptideHits`).

The definition asks nothing of `G`, which the results below constrain as each of them needs. For
nonnegative frequencies the values are nonnegative (`hitCountDist_nonneg`), and for frequencies
summing to `1` they sum to `1` over `k` (`tsum_hitCountDist`), so they are then a probability
distribution on `ℕ`. The coverage of the peptide set at a required display level `N`, the
frequency of the individuals with at least `N` hits
(`Domains.Biology.Immunology.PeptideVaccineCoverage.populationCoverage`), is its tail
`∑_{k ≥ N} P(n = k)` (`populationCoverage_eq_tsum_hitCountDist`). Its values are predictions,
conditional on the binding prediction behind `e` and on the estimated haplotype frequencies. -/
noncomputable def hitCountDist (e : A ⊕ B ⊕ C → ℕ) (G : A × B × C → ℝ) (k : ℕ) : ℝ :=
  ∑ g : (A × B × C) × (A × B × C) with hitCount e g = k, G g.1 * G g.2

-- The hit-count distribution of nonnegative haplotype frequencies is nonnegative.
theorem hitCountDist_nonneg (hG : ∀ h, 0 ≤ G h) (e : A ⊕ B ⊕ C → ℕ) (k : ℕ) :
    0 ≤ hitCountDist e G k :=
  Finset.sum_nonneg fun g _ => mul_nonneg (hG g.1) (hG g.2)

-- Only a count that some individual has carries weight.
private theorem hitCountDist_eq_zero_of_notMem_image
    (hk : k ∉ Finset.image (hitCount e) Finset.univ) : hitCountDist e G k = 0 :=
  Finset.sum_eq_zero fun g hg =>
    absurd (Finset.mem_image.2 ⟨g, Finset.mem_univ g, (Finset.mem_filter.1 hg).2⟩) hk

-- Summing the hit-count distribution over the counts that satisfy `p` adds the weights of the
-- individuals whose hit count satisfies `p`: the individuals are finitely many, so only the
-- finitely many counts that occur contribute.
private theorem tsum_ite_hitCountDist (e : A ⊕ B ⊕ C → ℕ) (G : A × B × C → ℝ) (p : ℕ → Prop)
    [DecidablePred p] :
    ∑' k, (if p k then hitCountDist e G k else 0) =
      ∑ g : (A × B × C) × (A × B × C) with p (hitCount e g), G g.1 * G g.2 := by
  rw [tsum_eq_sum (s := Finset.image (hitCount e) Finset.univ) fun k hk => by
    rw [hitCountDist_eq_zero_of_notMem_image hk, ite_self], ← Finset.sum_filter]
  simp only [hitCountDist]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  refine Finset.sum_congr (Finset.filter_congr fun g _ => ?_) fun _ _ => rfl
  simp

-- The individuals are partitioned by their hit count, so the hit-count distribution of haplotype
-- frequencies summing to `1` sums to `1` over the counts; with `hitCountDist_nonneg` it is then a
-- probability distribution on `ℕ`.
theorem tsum_hitCountDist (hG : ∑ h, G h = 1) (e : A ⊕ B ⊕ C → ℕ) :
    ∑' k, hitCountDist e G k = 1 := by
  rw [tsum_eq_sum (s := Finset.image (hitCount e) Finset.univ) fun k hk =>
    hitCountDist_eq_zero_of_notMem_image hk]
  simp only [hitCountDist]
  rw [Finset.sum_fiberwise_eq_sum_filter,
    show (Finset.univ.filter fun g : (A × B × C) × (A × B × C) =>
      hitCount e g ∈ Finset.image (hitCount e) Finset.univ) = Finset.univ from by simp,
    Fintype.sum_prod_type, ← Fintype.sum_mul_sum, hG, mul_one]

-- Equation (4): the coverage of the peptide set `V` at the required display level `N`, the weight
-- of the individuals with at least `N` peptide–HLA hits, which is their frequency when `G` is a
-- haplotype distribution, is the tail `∑_{k ≥ N}` of the hit-count distribution.
theorem populationCoverage_eq_tsum_hitCountDist (displays : Peptide → A ⊕ B ⊕ C → Bool)
    (G : A × B × C → ℝ) (V : Finset Peptide) (N : ℕ) :
    populationCoverage haplotypeAlleles displays G V N =
      ∑' k : Set.Ici N, hitCountDist (peptideHits displays V) G k := by
  rw [tsum_subtype, tsum_congr fun k =>
    show (Set.Ici N).indicator (hitCountDist (peptideHits displays V) G) k =
      if N ≤ k then hitCountDist (peptideHits displays V) G k else 0 from by
        simp [Set.indicator_apply], tsum_ite_hitCountDist, populationCoverage]
  refine Finset.sum_congr (Finset.filter_congr fun g _ => ?_) fun _ _ => rfl
  rw [hitCount_peptideHits]

/-! ### The genotype frequencies are Hardy–Weinberg proportions over haplotypes -/

-- Equation (1): the two inherited haplotypes are independent, so for a haplotype law `G` the
-- individual `g` has frequency `G g.1 * G g.2`. These are the masses of the genotype law of a
-- population whose alleles are the haplotypes, `HardyWeinberg.iidGenotype G`, which is the
-- offspring law under random union of gametes (`HardyWeinberg.offspring_eq_iidGenotype`). The
-- statement is the real-valued form of `HardyWeinberg.iidGenotype_apply`, for a law on any type.
theorem toReal_iidGenotype_apply {α : Type*} (G : PMF α) (g : α × α) :
    (HardyWeinberg.iidGenotype G g).toReal = (G g.1).toReal * (G g.2).toReal := by
  rw [show g = (g.1, g.2) from rfl, HardyWeinberg.iidGenotype_apply, ENNReal.toReal_mul]

-- Equations (1) and (3): the hit-count distribution of a haplotype law `G` is the law of the hit
-- count `hitCount e` under the Hardy–Weinberg genotype law `HardyWeinberg.iidGenotype G` of the
-- two independently inherited haplotypes.
theorem hitCountDist_eq_toReal_map_iidGenotype (e : A ⊕ B ⊕ C → ℕ) (G : PMF (A × B × C))
    (k : ℕ) :
    hitCountDist e (fun h => (G h).toReal) k =
      ((HardyWeinberg.iidGenotype G).map (hitCount e) k).toReal := by
  rw [hitCountDist, Finset.sum_filter, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun g _ => by split <;> simp [PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hk : hitCount e g = k
  · simp [hk, toReal_iidGenotype_apply]
  · simp [hk, Ne.symm hk]

/-- **Haplotype-based population coverage of a peptide vaccine** (Liu et al., 2020, equations
(1)–(4)). Take three loci with finite allele types `A`, `B` and `C` with decidable equality, so
that the haplotypes are the triples `A × B × C`, a candidate peptide set `V`, a prediction
`displays` of which alleles display which peptides, and a required display level `N`. Let
`parents` be a law on the pairs of haplotypes of a parental generation whose haplotype
frequencies, the masses of its gamete law, are `G`, and let the population be its offspring
generation under random union of gametes, `HardyWeinberg.offspring parents`. Then:

* the frequency of the individual formed by the haplotypes `g.1` and `g.2` is `G g.1 * G g.2`,
  the two inherited haplotypes being independent (equation (1));
* the law of the hit count `hitCount (peptideHits displays V)` under that genotype law is the
  hit-count distribution `hitCountDist (peptideHits displays V) G` of equations (2) and (3), the
  frequency of the individuals with exactly `k` hits;
* the coverage of `V` at the display level `N`, the frequency of the individuals with at least
  `N` hits, is the tail `∑_{k ≥ N}` of that distribution (equation (4)).

Every haplotype law arises this way: the gamete law of `HardyWeinberg.iidGenotype G` is `G`
(`HardyWeinberg.gamete_iidGenotype`), so a population of independently drawn haplotypes is such
an offspring generation. The coverage is a prediction, conditional on the binding prediction
behind `displays` and on the estimated haplotype frequencies.

Source: G. Liu, B. Carter, T. Bricken, S. Jain, M. Viard, M. Carrington and D. K. Gifford,
*Computationally optimized SARS-CoV-2 MHC class I and II vaccine formulations predicted to target
human haplotype distributions*, Cell Systems 11 (2020), 131–144, STAR Methods, equations (1)–(4),
with the genotype frequencies of equation (1) those of G. H. Hardy, *Mendelian proportions in a
mixed population*, Science 28 (1908), 49–50. -/
theorem offspring_hitCountDist_and_populationCoverage
    {parents : PMF ((A × B × C) × (A × B × C))} {G : A × B × C → ℝ}
    (hG : ∀ h, (HardyWeinberg.gamete parents h).toReal = G h)
    (displays : Peptide → A ⊕ B ⊕ C → Bool) (V : Finset Peptide) (N : ℕ) :
    (∀ g : (A × B × C) × (A × B × C),
        (HardyWeinberg.offspring parents g).toReal = G g.1 * G g.2) ∧
      (∀ k, ((HardyWeinberg.offspring parents).map (hitCount (peptideHits displays V)) k).toReal =
        hitCountDist (peptideHits displays V) G k) ∧
      populationCoverage haplotypeAlleles displays G V N =
        ∑' k : Set.Ici N, hitCountDist (peptideHits displays V) G k := by
  refine ⟨fun g => ?_, fun k => ?_, populationCoverage_eq_tsum_hitCountDist displays G V N⟩
  · rw [show g = (g.1, g.2) from rfl, HardyWeinberg.offspring_apply, ENNReal.toReal_mul, hG, hG]
  · rw [← funext hG, hitCountDist_eq_toReal_map_iidGenotype,
      HardyWeinberg.offspring_eq_iidGenotype]

end Domains.Biology.Immunology.HaplotypeVaccineCoverage
