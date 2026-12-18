/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.Card
public import Mathlib.Probability.IdentDistrib

/-!
# IBD score of a founder population

Nakatsuka, Moorjani, Rai et al. (2017) measure the strength of the founder event in the history of
an endogamous group by an **IBD score**. From the phased genomes of `n` members of the group, it is
the total genetic length of the segments identical by descent (IBD) shared by haplotypes of two
different members, counting only the segments between `3` and `20` centimorgans (cM) long, divided
by `C(2n, 2) - n` to normalize for the sample size. Self-matches, the segments that the two
haplotypes of one member share (internal homozygosity), are left out, as the source studies the
recessive diseases that do not owe their origin to marriages of close relatives; segments longer
than `20` cM are left out to focus on founder events rather than recent relatedness, and so are
the members found to be recently related to others in the sample. The source compares the groups
by the ratios of their scores to that of Finns.

The `2 n` haplotypes of a sample of `n` diploid individuals are `(k, h) : Fin n × Fin 2`, the
haplotype `h` of individual `k`. For each unordered pair `p : Sym2 (Fin n × Fin 2)` of haplotypes,
`seg p : Multiset ℝ` is the multiset of the genetic lengths of the IBD segments that the two
haplotypes share, and the windowed IBD length of `p` is the total length of those whose length lies
in the window `[ℓmin, ℓmax]` (`windowedLength`). The pairs of haplotypes of two different
individuals form `betweenPairs n`.

## Main definition

* `ibdScore n ℓmin ℓmax seg`: the sum of the windowed IBD lengths of the pairs in `betweenPairs n`,
  divided by `C(2n, 2) - n`.

## Main results

* `card_betweenPairs`: `betweenPairs n` has `C(2n, 2) - n = 2 n (n - 1) = 4 C(n, 2)` elements, so
  that the score is the mean windowed IBD length of the pairs of haplotypes of two different
  individuals (`choose_two_sub_eq_card`, `ibdScore_eq_sum_div_card`).
* `integral_ibdScore`: for `n ≥ 2`, if the windowed IBD length of every pair of haplotypes of two
  different individuals is integrable with integral `c`, then the score has integral `c`. Under a
  probability measure the score is thus an unbiased estimate of the expected windowed IBD length
  `c` of such a pair, whatever the sample size `n ≥ 2`.
* `integral_ibdScore_of_exchangeable`: if relabeling the haplotypes by any permutation leaves the
  joint law of the windowed IBD lengths of all pairs unchanged, and the windowed IBD length of some
  pair of haplotypes of two different individuals is integrable, then every such pair has the same
  expected windowed IBD length, which is the expected score.

## Conventions

The IBD score is a sample statistic, of the IBD segments detected in one sample; its integral under
a probability measure on the outcomes of sampling and detection is its expectation. Genetic lengths
are in centimorgans, and the source's window is `[3, 20]` cM. For `n ≤ 1` there is no pair of
haplotypes of two different individuals and `C(2n, 2) - n = 0` (`card_betweenPairs`), so that the
score is `0` by Lean's convention `x / 0 = 0`.

## References

* N. Nakatsuka, P. Moorjani, N. Rai et al., *The promise of discovering population-specific
  disease-associated genes in South Asia*, Nat. Genet. 49 (2017), 1403–1407, main text and Online
  Methods ("Phasing, IBD Detection, and IBD Score Algorithm").
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.IBDScore

-- The unordered pairs of haplotypes of two different individuals: the pairs
-- `s((k, h), (k', h'))` with `k ≠ k'`, whose pair of individuals `s(k, k')` is not diagonal.
def betweenPairs (n : ℕ) : Finset (Sym2 (Fin n × Fin 2)) :=
  {p | ¬ (p.map Prod.fst).IsDiag}

-- The windowed IBD length of a pair of haplotypes that share IBD segments of the lengths in `s`:
-- the total length of the segments whose length lies in the window `[ℓmin, ℓmax]`.
noncomputable def windowedLength (ℓmin ℓmax : ℝ) (s : Multiset ℝ) : ℝ :=
  (s.filter fun ℓ ↦ ℓmin ≤ ℓ ∧ ℓ ≤ ℓmax).sum

/-- The **IBD score** of a sample of `n` diploid individuals, whose `2 n` phased haplotypes are
`(k, h) : Fin n × Fin 2`, the haplotype `h` of individual `k`. For each unordered pair `p` of
haplotypes, `seg p` is the multiset of the genetic lengths of the segments identical by descent
(IBD) that the two haplotypes share, and the windowed IBD length of `p` is the total length of
those segments whose length lies in the window `[ℓmin, ℓmax]`. The IBD score is the sum of the
windowed IBD lengths of the unordered pairs `s((k, h), (k', h'))` of haplotypes of two different
individuals, `k ≠ k'`, divided by `C(2n, 2) - n`. The values of `seg` at the other pairs, a
haplotype with itself or the two haplotypes of one individual, do not enter. The denominator is
the number of pairs in the sum (`card_betweenPairs`, `choose_two_sub_eq_card`), so that the score
is their mean windowed IBD length (`ibdScore_eq_sum_div_card`); for `n ≤ 1` there is no such pair
(`card_betweenPairs`: their number is `2 n (n - 1)`), the denominator is `0`, and the score is `0`
by Lean's convention `x / 0 = 0`. The source measures genetic lengths in centimorgans and takes
the window `[3, 20]` cM.

Source: N. Nakatsuka, P. Moorjani, N. Rai et al., "The promise of discovering population-specific
disease-associated genes in South Asia", *Nature Genetics* 49 (2017), 1403–1407, main text and
Online Methods ("Phasing, IBD Detection, and IBD Score Algorithm"),
<https://doi.org/10.1038/ng.3917> (PMC5675555). -/
noncomputable def ibdScore (n : ℕ) (ℓmin ℓmax : ℝ) (seg : Sym2 (Fin n × Fin 2) → Multiset ℝ) :
    ℝ :=
  (∑ p ∈ betweenPairs n, windowedLength ℓmin ℓmax (seg p)) / (((2 * n).choose 2 : ℝ) - n)

-- Membership in `betweenPairs n`.
@[simp]
theorem mem_betweenPairs {n : ℕ} {p : Sym2 (Fin n × Fin 2)} :
    p ∈ betweenPairs n ↔ ¬ (p.map Prod.fst).IsDiag := by
  simp [betweenPairs]

-- The pair `s(a, b)` is in `betweenPairs n` exactly when `a` and `b` are haplotypes of two
-- different individuals.
theorem mk_mem_betweenPairs {n : ℕ} {a b : Fin n × Fin 2} :
    s(a, b) ∈ betweenPairs n ↔ a.1 ≠ b.1 := by
  simp

-- A pair of haplotypes of two different individuals is a pair of two different haplotypes.
theorem not_isDiag_of_mem_betweenPairs {n : ℕ} {p : Sym2 (Fin n × Fin 2)}
    (hp : p ∈ betweenPairs n) : ¬ p.IsDiag :=
  fun hd ↦ mem_betweenPairs.1 hp hd.map

-- The unordered pairs of two different haplotypes of one individual `k` are the pairs
-- `s((k, 0), (k, 1))`.
private theorem filter_isDiag_map_fst (n : ℕ) :
    ({p : Sym2 (Fin n × Fin 2) | ¬ p.IsDiag ∧ (p.map Prod.fst).IsDiag} : Finset _) =
      (univ : Finset (Fin n)).image fun k ↦ s((k, 0), (k, 1)) := by
  ext p
  induction p using Sym2.ind with
  | _ a b =>
    obtain ⟨k, i⟩ := a
    obtain ⟨k', j⟩ := b
    simp only [Sym2.mk_isDiag_iff, Sym2.map_mk, mem_filter, mem_univ, true_and, mem_image,
      Sym2.eq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, rfl⟩
      refine ⟨k, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · rintro ⟨l, ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩ <;> simp

-- The `C(2n, 2)` unordered pairs of two different haplotypes are the `n` pairs of the two
-- haplotypes of one individual and the pairs of haplotypes of two different individuals.
private theorem card_betweenPairs_add (n : ℕ) : #(betweenPairs n) + n = (2 * n).choose 2 := by
  have hnd : #({p : Sym2 (Fin n × Fin 2) | ¬ p.IsDiag} : Finset _) = (2 * n).choose 2 := by
    rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_comm]
  have hb : ({p : Sym2 (Fin n × Fin 2) | ¬ p.IsDiag} : Finset _).filter
      (fun p ↦ ¬ (p.map Prod.fst).IsDiag) = betweenPairs n := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_betweenPairs]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hd ↦ h hd.map, h⟩⟩
  have hw : #(({p : Sym2 (Fin n × Fin 2) | ¬ p.IsDiag} : Finset _).filter
      (fun p ↦ ¬ ¬ (p.map Prod.fst).IsDiag)) = n := by
    simp only [not_not, filter_filter]
    rw [filter_isDiag_map_fst, card_image_of_injective, card_univ, Fintype.card_fin]
    intro k l h
    simpa using h
  have h := card_filter_add_card_filter_not
    (s := ({p : Sym2 (Fin n × Fin 2) | ¬ p.IsDiag} : Finset _))
    (fun p ↦ ¬ (p.map Prod.fst).IsDiag)
  rwa [hb, hw, hnd] at h

-- `C(2n, 2) = 2 n (n - 1) + n`, so that the subtraction `C(2n, 2) - n` is exact in `ℕ`.
private theorem choose_two_two_mul (n : ℕ) : (2 * n).choose 2 = 2 * n * (n - 1) + n := by
  rcases n with _ | m
  · simp
  · rw [Nat.choose_two_right, Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      Nat.div_eq_of_eq_mul_right two_pos]
    ring

/-- **The haplotype pairs counted by the IBD score.** For `n` diploid individuals, the unordered
pairs of haplotypes of two different individuals, the pairs `s((k, h), (k', h'))` of
`betweenPairs n` with `k ≠ k'`, number `C(2n, 2) - n`: their number plus `n` is `C(2n, 2)`, the
number of unordered pairs of two different haplotypes among the `2 n`
(`Sym2.card_subtype_not_diag`), so that the subtraction is exact in `ℕ`. Moreover
`C(2n, 2) - n = 2 n (n - 1) = 4 C(n, 2)`. These identities hold for every `n`.

The IBD score is that of N. Nakatsuka, P. Moorjani, N. Rai et al., "The promise of discovering
population-specific disease-associated genes in South Asia", *Nature Genetics* 49 (2017),
1403–1407, Online Methods ("Phasing, IBD Detection, and IBD Score Algorithm"),
<https://doi.org/10.1038/ng.3917> (PMC5675555). -/
theorem card_betweenPairs (n : ℕ) :
    #(betweenPairs n) + n = (2 * n).choose 2 ∧ #(betweenPairs n) = (2 * n).choose 2 - n ∧
      (2 * n).choose 2 - n = 2 * n * (n - 1) ∧ 2 * n * (n - 1) = 4 * n.choose 2 := by
  refine ⟨card_betweenPairs_add n, Nat.eq_sub_of_add_eq (card_betweenPairs_add n),
    Nat.sub_eq_of_eq_add (choose_two_two_mul n), ?_⟩
  rw [Nat.choose_two_right, show 4 = 2 * 2 from rfl, mul_assoc 2 2,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, mul_assoc]

-- The denominator of the IBD score is the number of pairs of haplotypes of two different
-- individuals, for every `n`.
theorem choose_two_sub_eq_card (n : ℕ) :
    ((2 * n).choose 2 : ℝ) - n = #(betweenPairs n) := by
  rw [← card_betweenPairs_add n]
  push_cast
  ring

-- The IBD score is the mean windowed IBD length of the pairs of haplotypes of two different
-- individuals (`0` for `n ≤ 1`, when there is none).
theorem ibdScore_eq_sum_div_card (n : ℕ) (ℓmin ℓmax : ℝ)
    (seg : Sym2 (Fin n × Fin 2) → Multiset ℝ) :
    ibdScore n ℓmin ℓmax seg =
      (∑ p ∈ betweenPairs n, windowedLength ℓmin ℓmax (seg p)) / #(betweenPairs n) := by
  rw [ibdScore, choose_two_sub_eq_card]

-- For `n ≥ 2` there are pairs of haplotypes of two different individuals.
theorem card_betweenPairs_pos {n : ℕ} (hn : 2 ≤ n) : 0 < #(betweenPairs n) := by
  rw [(card_betweenPairs n).2.1, (card_betweenPairs n).2.2.1]
  exact Nat.mul_pos (Nat.mul_pos two_pos (by omega)) (by omega)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Expected IBD score.** Let `μ` be a measure on the outcomes `ω` of sampling and IBD
detection, for example a probability measure, under which the integrals are expectations. For a
sample of `n ≥ 2` diploid individuals, let `seg ω p` be the multiset of the genetic lengths of the
IBD segments that the unordered pair `p` of haplotypes shares at the outcome `ω`. Suppose that for
every pair `p` of haplotypes of two different individuals (`p ∈ betweenPairs n`), the windowed IBD
length of `p`, the total length `windowedLength ℓmin ℓmax (seg ω p)` of the segments whose length
lies in `[ℓmin, ℓmax]`, is integrable with integral `c`, the same for every such pair. Then the IBD
score has integral `c`, whatever the sample size `n ≥ 2`. Under a probability measure this says
`E[IBD_n] = c`: the score is an unbiased estimate of the expected windowed IBD length `c` of a
pair of haplotypes of two different individuals.

The IBD score is that of N. Nakatsuka, P. Moorjani, N. Rai et al., "The promise of discovering
population-specific disease-associated genes in South Asia", *Nature Genetics* 49 (2017),
1403–1407, Online Methods ("Phasing, IBD Detection, and IBD Score Algorithm"),
<https://doi.org/10.1038/ng.3917> (PMC5675555). -/
theorem integral_ibdScore {n : ℕ} (hn : 2 ≤ n) {ℓmin ℓmax : ℝ}
    {seg : Ω → Sym2 (Fin n × Fin 2) → Multiset ℝ} {c : ℝ}
    (hint : ∀ p ∈ betweenPairs n, Integrable (fun ω ↦ windowedLength ℓmin ℓmax (seg ω p)) μ)
    (hmean : ∀ p ∈ betweenPairs n, ∫ ω, windowedLength ℓmin ℓmax (seg ω p) ∂μ = c) :
    ∫ ω, ibdScore n ℓmin ℓmax (seg ω) ∂μ = c := by
  have hpos : (0 : ℝ) < #(betweenPairs n) := by exact_mod_cast card_betweenPairs_pos hn
  simp only [ibdScore_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ hint, Finset.sum_congr rfl hmean, sum_const,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

-- Any unordered pair of two different elements is mapped to any other by some permutation.
private theorem exists_perm_map_eq {α : Type*} {p q : Sym2 α} (hp : ¬ p.IsDiag)
    (hq : ¬ q.IsDiag) : ∃ σ : Equiv.Perm α, p.map σ = q := by
  classical
  induction p using Sym2.ind with
  | _ a b =>
  induction q using Sym2.ind with
  | _ c d =>
  rw [Sym2.mk_isDiag_iff] at hp hq
  have hb : Equiv.swap a c b ≠ c := fun h ↦
    hp ((Equiv.swap a c).injective (h.trans (Equiv.swap_apply_left a c).symm)).symm
  refine ⟨(Equiv.swap a c).trans (Equiv.swap (Equiv.swap a c b) d), ?_⟩
  rw [Sym2.map_mk, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hb.symm hq, Equiv.swap_apply_left]

/-- **Expected IBD score of exchangeable haplotypes.** Let `μ` be a measure on the outcomes `ω` of
sampling and IBD detection, for example a probability measure, under which the integrals are
expectations. For a sample of `n` diploid individuals, let `seg ω p` be the multiset of the genetic
lengths of the IBD segments that the unordered pair `p` of haplotypes shares at the outcome `ω`,
and `L ω p = windowedLength ℓmin ℓmax (seg ω p)` its windowed IBD length, the total length of the
segments whose length lies in `[ℓmin, ℓmax]`. Suppose that the `2 n` haplotypes are exchangeable as
far as these lengths go: for every permutation `σ` of the haplotypes, the random family
`p ↦ L ω (p.map σ)` of the windowed IBD lengths of the relabeled pairs has the same joint law
under `μ` as the family `p ↦ L ω p` (both almost everywhere measurable, for the product
σ-algebra on families). Let `p₀` be a pair of haplotypes of two different individuals
(`p₀ ∈ betweenPairs n`, which has `2 n (n - 1)` elements by `card_betweenPairs`, so that `n ≥ 2`)
whose windowed IBD length `L · p₀` is integrable. Then
every pair `p` of haplotypes of two different individuals has the same integral of `L · p` as `p₀`,
and the IBD score has that integral too. Under a probability measure this says
`E[IBD_n] = E[L p₀]`, the expected windowed IBD length common to these pairs.

The IBD score is that of N. Nakatsuka, P. Moorjani, N. Rai et al., "The promise of discovering
population-specific disease-associated genes in South Asia", *Nature Genetics* 49 (2017),
1403–1407, Online Methods ("Phasing, IBD Detection, and IBD Score Algorithm"),
<https://doi.org/10.1038/ng.3917> (PMC5675555). -/
theorem integral_ibdScore_of_exchangeable {n : ℕ} {ℓmin ℓmax : ℝ}
    {seg : Ω → Sym2 (Fin n × Fin 2) → Multiset ℝ}
    (hexch : ∀ σ : Equiv.Perm (Fin n × Fin 2),
      IdentDistrib (fun ω p ↦ windowedLength ℓmin ℓmax (seg ω (p.map σ)))
        (fun ω p ↦ windowedLength ℓmin ℓmax (seg ω p)) μ μ)
    {p₀ : Sym2 (Fin n × Fin 2)} (hp₀ : p₀ ∈ betweenPairs n)
    (hint : Integrable (fun ω ↦ windowedLength ℓmin ℓmax (seg ω p₀)) μ) :
    (∀ p ∈ betweenPairs n, ∫ ω, windowedLength ℓmin ℓmax (seg ω p) ∂μ =
        ∫ ω, windowedLength ℓmin ℓmax (seg ω p₀) ∂μ) ∧
      ∫ ω, ibdScore n ℓmin ℓmax (seg ω) ∂μ = ∫ ω, windowedLength ℓmin ℓmax (seg ω p₀) ∂μ := by
  have hident : ∀ p ∈ betweenPairs n,
      IdentDistrib (fun ω ↦ windowedLength ℓmin ℓmax (seg ω p))
        (fun ω ↦ windowedLength ℓmin ℓmax (seg ω p₀)) μ μ := by
    intro p hp
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq (not_isDiag_of_mem_betweenPairs hp₀)
      (not_isDiag_of_mem_betweenPairs hp)
    have h := (hexch σ).comp (measurable_pi_apply p₀)
    simpa only [Function.comp_def, hσ] using h
  have hn : 2 ≤ n := by
    by_contra h
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    exact mem_betweenPairs.1 hp₀ (Sym2.isDiag_of_subsingleton _)
  have hmean : ∀ p ∈ betweenPairs n, ∫ ω, windowedLength ℓmin ℓmax (seg ω p) ∂μ =
      ∫ ω, windowedLength ℓmin ℓmax (seg ω p₀) ∂μ := fun p hp ↦ (hident p hp).integral_eq
  exact ⟨hmean, integral_ibdScore hn (fun p hp ↦ (hident p hp).integrable_iff.2 hint) hmean⟩

end Domains.Biology.PopulationGenetics.IBDScore
