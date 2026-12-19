/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Card
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Sym

/-!
# Standardized index of association

A sample of `n` haploid isolates typed at `l` loci is `x : Fin n → Fin l → α`: isolate `a`
carries allele `x a j` at locus `j`. The sample frequency of allele `i` at locus `j` is
`p_ij = #{a | x a j = i} / n`, and the unbiased gene diversity at locus `j` is
`h_j = n / (n - 1) * (1 - ∑_i p_ij ^ 2)`, the sum running over the alleles that occur at `j`. For
an unordered pair `{a, b}` of distinct isolates, `D` is the number of loci at which `a` and `b`
carry different alleles, the Hamming distance between `x a` and `x b`, and `D_j` is `1` if they
differ at locus `j` and `0` otherwise. Over the `M = n.choose 2` pairs, `V_D` is the variance of
`D` with divisor `M`, `Cov(D_j, D_k)` is the covariance of `D_j` and `D_k` with divisor `M`, and
`V_e = ∑_j h_j * (1 - h_j)`.

## Main definition

* `standardizedIndexOfAssociation x`: the standardized index of association
  `I_A^S = (V_D / V_e - 1) / (l - 1)`, read with Lean's convention `t / 0 = 0`. The index is
  meant for `V_e > 0`; the formula gives `-1 / (l - 1)` when `V_e = 0`
  (`standardizedIndexOfAssociation_of_expectedMismatchVariance_eq_zero`), as for every sample
  with `n ≤ 1` (`expectedMismatchVariance_of_le_one`), and `0` when `l = 1`
  (`standardizedIndexOfAssociation_of_fin_one`).

## Main results

Every statement holds for all `n` and `l`. For `n ≤ 1` there is no pair, every mean and variance
over the pairs is `0`, and so is every `h_j` (`geneDiversity_of_le_one`).

* `locusMismatch_mean_variance`: `D = ∑_j D_j` on every pair; the fraction of the pairs that
  differ at locus `j` is `h_j`, and the variance of `D_j` over the pairs is `h_j * (1 - h_j)`;
  the mean of `D` is `∑_j h_j`; and `0 ≤ h_j ≤ 1`.
* `mismatchVariance_eq_add_sum_mismatchCovariance`:
  `V_D = V_e + ∑_j ∑_{k ≠ j} Cov(D_j, D_k)`, and `Cov(D_j, D_k)` is the fraction of the pairs
  that differ at both loci minus `h_j * h_k`.
* `expectedMismatchVariance_pos_iff`: `V_e > 0` exactly when some locus has `0 < h_j < 1`. As
  `V_e ≥ 0` (`expectedMismatchVariance_nonneg`), `V_e = 0` otherwise, and then `V_D = 0` too
  (`mismatchVariance_eq_zero`).
* `standardizedIndexOfAssociation_eq_covariance_ratio`: when `V_e ≠ 0`,
  `V_D / V_e - 1 = (∑_j ∑_{k ≠ j} Cov(D_j, D_k)) / V_e`, and
  `I_A^S = ((∑_j ∑_{k ≠ j} Cov(D_j, D_k)) / (l * (l - 1))) / (V_e / l)`, the mean of these
  `l * (l - 1)` covariances divided by the mean `V_e / l` of the `l` variances `h_j * (1 - h_j)`
  (both sides are `0` when `l = 1`). So `I_A^S = 0` when all the covariances vanish, and for
  `l ≥ 2`, `I_A^S > 0` exactly when their sum is positive.
* `mismatchVariance_permutation_mean`: permuting the alleles among the isolates, independently at
  each locus, leaves every `h_j` and `V_e` unchanged; averaged over the `(n!) ^ l` such
  permutations, `V_D` is exactly `V_e`, and when `V_e ≠ 0` the average of `I_A^S` is `0`.

## Implementation notes

* The pairs are the non-diagonal elements of `Sym2 (Fin n)` (`IsolatePair n`, with
  `n.choose 2` elements by `card_isolatePair`), and `D` is Mathlib's `hammingDist`.
* `V_D` is `MathlibExt.Probability.FiniteProbability.sampleVar`, whose divisor is the number `M`
  of pairs, and `Cov(D_j, D_k)` is `MathlibExt.Probability.FiniteProbability.covariance` under the
  uniform weight `1 / M` on the pairs.
* The program LIAN 3.7 divides by `M - 1` in `V_D` and leaves `V_e` unchanged; the permutation
  mean of `V_D` is exactly `V_e` for the divisor `M` used here.
* For `n ≥ 2` the mean of `D` over the pairs is `n / (n - 1)` times Maynard Smith et al.'s
  `∑_j (1 - ∑_i p_ij ^ 2)`: the factor `n / (n - 1)` in LIAN's `h_j` makes it exactly `∑_j h_j`
  (`sampleMean_mismatchCount`).

## References

* J. Maynard Smith, N. H. Smith, M. O'Rourke and B. G. Spratt, *How clonal are bacteria?*,
  Proc. Natl. Acad. Sci. USA 90 (1993), 4384–4388, <https://doi.org/10.1073/pnas.90.10.4384>,
  Materials and Methods, "A Measure of Association" (pp. 4384–4385): for individuals typed at
  several loci, with `h_j = 1 - ∑_i p_ij ^ 2` (no factor `n / (n - 1)`) and `K` the number of
  loci at which two individuals differ, they give `∑_j h_j` as the mean difference between two
  individuals (Eq. 1) and `V_E = ∑_j h_j * (1 - h_j)` as the expected variance of `K` with no
  linkage disequilibrium (Eq. 2), and define the index of association `I_A = V_O / V_E - 1`,
  `V_O` the observed variance of `K` (Eq. 3), which has expected value zero if there is no
  association between loci and whose first use they attribute to A. H. D. Brown, M. W. Feldman
  and E. Nevo (Genetics 96 (1980), 523–536).
* R. R. Hudson, *Analytical results concerning linkage disequilibrium in models with genetic
  transformation and conjugation*, J. Evol. Biol. 7 (1994), 535–548,
  <https://doi.org/10.1046/j.1420-9101.1994.7050535.x>, which the LIAN 3.7 documentation
  (§4.2.1) cites for the scaling of `I_A` with `l - 1` that `I_A^S` removes.
* B. Haubold and R. R. Hudson, *LIAN 3.0: detecting linkage disequilibrium in multilocus data*,
  Bioinformatics 16 (2000), 847–849, <https://doi.org/10.1093/bioinformatics/16.9.847>.
* B. Haubold, *lian, v. 3.7: Program for LInkage ANalysis* (2014), the file `lianDoc.pdf` of the
  archive `lian_3.7.tgz`, "Source code including documentation", linked from
  <https://guanine.evolbio.mpg.de/lian/>: §3.1 and the listing of `monteCarlo.c` (the Monte Carlo
  test, which shuffles the alleles among the isolates at each locus), §4.2.1 (`h_j` with the
  factor `n / (n - 1)`, `I_A` and `I_A^S`) and the listing of `summaryStatistics.c` (`V_D` with
  divisor `M - 1`).
* R. Daniels, H.-H. Chang, P. D. Séne, D. C. Park, D. E. Neafsey, S. F. Schaffner, et al.,
  *Genetic surveillance detects both clonal and epidemic transmission of malaria following
  enhanced intervention in Senegal*, PLoS ONE 8 (2013), e60780,
  <https://doi.org/10.1371/journal.pone.0060780>, Methods (Data Analysis): `I_A^S` computed with
  LIAN 3.5 and 10,000 resamplings.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.IndexOfAssociation

open Finset MathlibExt.Probability.FiniteProbability

/-! ### Pairs of isolates -/

-- The unordered pairs `{a, b}` of distinct isolates among `n`: the non-diagonal elements of
-- `Sym2 (Fin n)`. There are `n.choose 2` of them (`card_isolatePair`).
abbrev IsolatePair (n : ℕ) : Type := {z : Sym2 (Fin n) // ¬z.IsDiag}

theorem card_isolatePair (n : ℕ) : Fintype.card (IsolatePair n) = n.choose 2 := by
  simpa using Sym2.card_subtype_not_diag (α := Fin n)

-- A sum over the pairs is a sum over the ordered pairs `(a, b)` with `a < b`.
theorem sum_isolatePair (n : ℕ) (f : Sym2 (Fin n) → ℝ) :
    ∑ z : IsolatePair n, f z.1 =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag with p.1 < p.2, f s(p.1, p.2) := by
  have h : ∑ z : IsolatePair n, f z.1 =
      ∑ z ∈ (univ : Finset (Sym2 (Fin n))) with ¬z.IsDiag, f z := by
    rw [← sum_subtype_eq_sum_filter, subtype_univ]
  rw [h, ← sum_sym2_filter_not_isDiag, sym2_univ]

private theorem two_mul_sum_offDiag_lt {n : ℕ} {g : Fin n → Fin n → ℝ}
    (hg : ∀ a b, g a b = g b a) (h0 : ∀ a, g a a = 0) :
    2 * ∑ p ∈ (univ : Finset (Fin n)).offDiag with p.1 < p.2, g p.1 p.2 = ∑ a, ∑ b, g a b := by
  have hswap : ∑ p ∈ (univ : Finset (Fin n)).offDiag with ¬p.1 < p.2, g p.1 p.2 =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag with p.1 < p.2, g p.1 p.2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_offDiag, mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨hp.1.symm, lt_of_le_of_ne (not_lt.1 hp.2) hp.1.symm⟩
    · intro p hp
      simp only [mem_filter, mem_offDiag, mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨hp.1.symm, not_lt.2 hp.2.le⟩
    · intro p _
      rfl
    · intro p _
      rfl
    · intro p _
      exact hg _ _
  rw [← sum_product' univ univ g, ← diag_union_offDiag,
    sum_union (disjoint_diag_offDiag _), sum_diag]
  simp only [h0, sum_const_zero, zero_add]
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Fin n)).offDiag
    (fun p : Fin n × Fin n ↦ p.1 < p.2) (fun p : Fin n × Fin n ↦ g p.1 p.2), hswap, two_mul]

-- For a symmetric `g` vanishing on the diagonal, the sum over the unordered pairs is half the
-- sum over all ordered pairs.
theorem sum_isolatePair_lift {n : ℕ} (g : {g : Fin n → Fin n → ℝ // ∀ a b, g a b = g b a})
    (h0 : ∀ a, g.1 a a = 0) :
    ∑ z : IsolatePair n, Sym2.lift g z.1 = (∑ a, ∑ b, g.1 a b) / 2 := by
  rw [sum_isolatePair, ← two_mul_sum_offDiag_lt g.2 h0]
  simp only [Sym2.lift_mk]
  ring

variable {α : Type*} [DecidableEq α] {n l : ℕ}

/-! ### The index of association -/

-- The sample frequency `p_ij = #{a | x a j = i} / n` of allele `i` at locus `j`, in a sample
-- `x : Fin n → Fin l → α` whose isolate `a` carries allele `x a j` at locus `j`.
noncomputable def alleleFreq (x : Fin n → Fin l → α) (i : α) (j : Fin l) : ℝ :=
  (#{a | x a j = i} : ℝ) / n

-- The alleles that occur at locus `j`.
def alleles (x : Fin n → Fin l → α) (j : Fin l) : Finset α :=
  univ.image fun a ↦ x a j

-- The unbiased gene diversity `h_j = n / (n - 1) * (1 - ∑_i p_ij ^ 2)` at locus `j`, the sum
-- running over the alleles that occur at `j` (any other allele has `p_ij = 0`).
noncomputable def geneDiversity (x : Fin n → Fin l → α) (j : Fin l) : ℝ :=
  n / (n - 1) * (1 - ∑ i ∈ alleles x j, alleleFreq x i j ^ 2)

-- The number `D` of loci at which the two isolates of a pair carry different alleles: the
-- Hamming distance between their multilocus haplotypes.
def mismatchCount (x : Fin n → Fin l → α) (z : IsolatePair n) : ℕ :=
  Sym2.lift ⟨fun a b ↦ hammingDist (x a) (x b), fun _ _ ↦ hammingDist_comm _ _⟩ z.1

-- The variance `V_D` of `D` over the `M = n.choose 2` pairs, with divisor `M`.
noncomputable def mismatchVariance (x : Fin n → Fin l → α) : ℝ :=
  sampleVar fun z ↦ (mismatchCount x z : ℝ)

-- The variance `V_e = ∑_j h_j * (1 - h_j)` expected under linkage equilibrium.
noncomputable def expectedMismatchVariance (x : Fin n → Fin l → α) : ℝ :=
  ∑ j, geneDiversity x j * (1 - geneDiversity x j)

/-- **Standardized index of association** (Haubold and Hudson 2000). For a sample
`x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci, isolate `a` carrying allele
`x a j` at locus `j`, let `p_ij = #{a | x a j = i} / n` be the sample frequency of allele `i` at
locus `j`, and `h_j = n / (n - 1) * (1 - ∑_i p_ij ^ 2)` the unbiased gene diversity at locus `j`,
the sum running over the alleles that occur at `j`. For an unordered pair `{a, b}` of distinct
isolates let `D` be the number of loci `j` with `x a j ≠ x b j`, and let
`V_D = (1 / M) * ∑ (D - D̄) ^ 2`, where `D̄ = (1 / M) * ∑ D`, be the variance of `D` over the
`M = n.choose 2` pairs, the sums running over the pairs. With `V_e = ∑_j h_j * (1 - h_j)`, the
standardized index of association is

`I_A^S = (V_D / V_e - 1) / (l - 1)`.

The index is meant for `n ≥ 2`, `l ≥ 2` and `V_e > 0`; the divisions are read with Lean's
convention `t / 0 = 0`. Here `V_D / V_e - 1` is the index of association `I_A` of Maynard Smith
et al. (1993, Eq. 3), who write `h_j = 1 - ∑_i p_ij ^ 2` without the factor `n / (n - 1)`. The
LIAN 3.7 documentation (§4.2.1) gives the formulas for `h_j` and `I_A^S` used here and divides
`I_A` by `l - 1`, citing Hudson (1994) for its scaling with `l - 1`; LIAN 3.7's code divides by
`M - 1` instead of `M` in `V_D` and leaves `V_e` unchanged. -/
noncomputable def standardizedIndexOfAssociation (x : Fin n → Fin l → α) : ℝ :=
  (mismatchVariance x / expectedMismatchVariance x - 1) / (l - 1)

-- The mismatch indicator `D_j` of a pair at locus `j`: `1` if its isolates carry different
-- alleles there, `0` otherwise.
noncomputable def locusMismatch (x : Fin n → Fin l → α) (j : Fin l) (z : IsolatePair n) : ℝ :=
  Sym2.lift ⟨fun a b ↦ if x a j = x b j then 0 else 1, fun a b ↦ by simp only [eq_comm]⟩ z.1

-- The covariance `Cov(D_j, D_k)` of the mismatch indicators at loci `j` and `k` over the pairs,
-- with divisor `M`: the covariance under the uniform weight `1 / M` on the pairs.
noncomputable def mismatchCovariance (x : Fin n → Fin l → α) (j k : Fin l) : ℝ :=
  covariance (fun _ : IsolatePair n ↦ (Fintype.card (IsolatePair n) : ℝ)⁻¹)
    (locusMismatch x j) (locusMismatch x k)

@[simp]
theorem locusMismatch_mk (x : Fin n → Fin l → α) (j : Fin l) {a b : Fin n}
    (h : ¬s(a, b).IsDiag) :
    locusMismatch x j ⟨s(a, b), h⟩ = if x a j = x b j then 0 else 1 :=
  rfl

@[simp]
theorem mismatchCount_mk (x : Fin n → Fin l → α) {a b : Fin n} (h : ¬s(a, b).IsDiag) :
    mismatchCount x ⟨s(a, b), h⟩ = hammingDist (x a) (x b) :=
  rfl

-- With at most one isolate every gene diversity, and so `V_e`, is `0`.
theorem geneDiversity_of_le_one (x : Fin n → Fin l → α) (hn : n ≤ 1) (j : Fin l) :
    geneDiversity x j = 0 := by
  rw [geneDiversity]
  interval_cases n <;> simp

theorem expectedMismatchVariance_of_le_one (x : Fin n → Fin l → α) (hn : n ≤ 1) :
    expectedMismatchVariance x = 0 := by
  simp [expectedMismatchVariance, geneDiversity_of_le_one x hn]

-- The values the formula gives, with `t / 0 = 0`, where the index is not meant to be used:
-- `-1 / (l - 1)` when `V_e = 0`, and `0` at a single locus.
theorem standardizedIndexOfAssociation_of_expectedMismatchVariance_eq_zero
    (x : Fin n → Fin l → α) (h : expectedMismatchVariance x = 0) :
    standardizedIndexOfAssociation x = -1 / (l - 1) := by
  rw [standardizedIndexOfAssociation, h, div_zero, zero_sub]

theorem standardizedIndexOfAssociation_of_fin_one (x : Fin n → Fin 1 → α) :
    standardizedIndexOfAssociation x = 0 := by
  rw [standardizedIndexOfAssociation, Nat.cast_one, sub_self, div_zero]

/-! ### Mismatch indicators -/

theorem mismatchCount_eq_sum (x : Fin n → Fin l → α) (z : IsolatePair n) :
    (mismatchCount x z : ℝ) = ∑ j, locusMismatch x j z := by
  obtain ⟨z, hz⟩ := z
  induction z using Sym2.ind with
  | _ a b =>
    rw [mismatchCount_mk, hammingDist, natCast_card_filter]
    exact sum_congr rfl fun j _ ↦ by rw [locusMismatch_mk, ite_not]

theorem locusMismatch_eq_zero_or_one (x : Fin n → Fin l → α) (j : Fin l) (z : IsolatePair n) :
    locusMismatch x j z = 0 ∨ locusMismatch x j z = 1 := by
  obtain ⟨z, hz⟩ := z
  induction z using Sym2.ind with
  | _ a b =>
    rw [locusMismatch_mk]
    split_ifs <;> simp

-- The ordered pairs of isolates, the diagonal included, that agree at locus `j` number
-- `∑_i c_i ^ 2`, with `c_i` the number of isolates carrying allele `i` there.
theorem sum_sum_ite_eq_sum_sq (x : Fin n → Fin l → α) (j : Fin l) :
    ∑ a, ∑ b, (if x a j = x b j then (1 : ℝ) else 0) =
      ∑ i ∈ alleles x j, (#{a | x a j = i} : ℝ) ^ 2 := by
  have h : ∀ a, ∑ b, (if x a j = x b j then (1 : ℝ) else 0) = #{b | x b j = x a j} := by
    intro a
    rw [sum_boole]
    congr 2
    ext b
    simp [eq_comm]
  simp_rw [h]
  rw [sum_comp (fun i ↦ (#{b | x b j = i} : ℝ)) (fun a ↦ x a j)]
  simp [alleles, sq, nsmul_eq_mul]

theorem sum_locusMismatch (x : Fin n → Fin l → α) (j : Fin l) :
    ∑ z, locusMismatch x j z =
      ((n : ℝ) ^ 2 - ∑ i ∈ alleles x j, (#{a | x a j = i} : ℝ) ^ 2) / 2 := by
  have hsymm : ∀ a b : Fin n, (if x a j = x b j then (0 : ℝ) else 1) =
      if x b j = x a j then 0 else 1 := fun a b ↦ by simp only [eq_comm]
  have hl : ∀ z : IsolatePair n, locusMismatch x j z =
      Sym2.lift ⟨fun a b ↦ if x a j = x b j then (0 : ℝ) else 1, hsymm⟩ z.1 := fun _ ↦ rfl
  have h1 : ∀ a b : Fin n, (if x a j = x b j then (0 : ℝ) else 1) =
      1 - if x a j = x b j then 1 else 0 := fun a b ↦ by split_ifs <;> simp
  simp_rw [hl]
  rw [sum_isolatePair_lift _ (fun a ↦ by simp), ← sum_sum_ite_eq_sum_sq]
  simp_rw [h1, sum_sub_distrib]
  simp [sq]

theorem geneDiversity_eq (x : Fin n → Fin l → α) (j : Fin l) :
    geneDiversity x j =
      n / (n - 1) * (1 - (∑ i ∈ alleles x j, (#{a | x a j = i} : ℝ) ^ 2) / (n : ℝ) ^ 2) := by
  simp only [geneDiversity, alleleFreq, div_pow, ← sum_div]

theorem sampleMean_locusMismatch (x : Fin n → Fin l → α) (j : Fin l) :
    sampleMean (locusMismatch x j) = geneDiversity x j := by
  rw [sampleMean_eq_sum_div, sum_locusMismatch, geneDiversity_eq, card_isolatePair,
    Nat.cast_choose_two]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · have h0 : (n : ℝ) ≠ 0 := by positivity
    have h1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp

-- A `0`–`1` valued function has variance `m * (1 - m)`, with `m` its mean.
private theorem sampleVar_eq_of_zero_or_one {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, f i = 0 ∨ f i = 1) : sampleVar f = sampleMean f * (1 - sampleMean f) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [sampleVar, sampleMean_eq_sum_div]
  · have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    have hsq : ∀ i, f i ^ 2 = f i := fun i ↦ by rcases hf i with h | h <;> simp [h]
    rw [sampleVar, sum_sq_sub_sampleMean]
    simp only [hsq]
    rw [← card_mul_sampleMean f]
    field_simp

theorem sampleVar_locusMismatch (x : Fin n → Fin l → α) (j : Fin l) :
    sampleVar (locusMismatch x j) = geneDiversity x j * (1 - geneDiversity x j) := by
  rw [sampleVar_eq_of_zero_or_one (locusMismatch_eq_zero_or_one x j), sampleMean_locusMismatch]

theorem geneDiversity_nonneg (x : Fin n → Fin l → α) (j : Fin l) : 0 ≤ geneDiversity x j := by
  rw [← sampleMean_locusMismatch, sampleMean_eq_sum_div]
  refine div_nonneg (sum_nonneg fun z _ ↦ ?_) (Nat.cast_nonneg _)
  rcases locusMismatch_eq_zero_or_one x j z with h | h <;> simp [h]

theorem geneDiversity_le_one (x : Fin n → Fin l → α) (j : Fin l) : geneDiversity x j ≤ 1 := by
  rw [← sampleMean_locusMismatch, sampleMean_eq_sum_div]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc ∑ z, locusMismatch x j z ≤ ∑ _z : IsolatePair n, (1 : ℝ) :=
        sum_le_sum fun z _ ↦ by
          rcases locusMismatch_eq_zero_or_one x j z with h | h <;> simp [h]
    _ = Fintype.card (IsolatePair n) := by simp

theorem sampleMean_mismatchCount (x : Fin n → Fin l → α) :
    sampleMean (fun z ↦ (mismatchCount x z : ℝ)) = ∑ j, geneDiversity x j := by
  simp_rw [mismatchCount_eq_sum, ← sampleMean_locusMismatch, sampleMean_eq_sum_div, sum_div]
  exact sum_comm

/-- **Mismatch frequency and variance at a locus in the index of association.** For a sample
`x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci and a locus `j`, let `D_j` be
`1` on an unordered pair of distinct isolates that carry different alleles at `j` and `0`
otherwise, and let `D` be the number of loci at which the pair differs. Over the
`M = n.choose 2` pairs, with divisor `M`:

* `D = ∑_k D_k` on every pair;
* the mean of `D_j`, the fraction of the pairs that differ at `j`, is the unbiased gene
  diversity `h_j = n / (n - 1) * (1 - ∑_i p_ij ^ 2)`, where `p_ij = #{a | x a j = i} / n` and the
  sum runs over the alleles that occur at `j`;
* the variance of `D_j` is `h_j * (1 - h_j)`;
* the mean of `D` is `∑_k h_k`;
* `0 ≤ h_j ≤ 1`.

For `n ≥ 2` the mean of `D_j` is the probability that a pair drawn uniformly at random differs
at `j`. For `n ≤ 1` there is no pair, and the means, the variance and `h_j` are `0`. Maynard
Smith et al. (1993, Eqs. 1–2) give the mean of `D` and its variance expected with no linkage
disequilibrium in the same form, with `1 - ∑_i p_ij ^ 2` (no factor `n / (n - 1)`) in place of
`h_j`. LIAN compares the variance of `D` with `V_e = ∑_j h_j * (1 - h_j)` computed from the
unbiased `h_j` above (Haubold and Hudson 2000; LIAN 3.7 documentation, §1 and §4.2.1, and the
listing of `summaryStatistics.c`), which by this theorem is the sum over the loci of the
variances of the `D_j`. -/
theorem locusMismatch_mean_variance (x : Fin n → Fin l → α) (j : Fin l) :
    (∀ z, (mismatchCount x z : ℝ) = ∑ k, locusMismatch x k z) ∧
      sampleMean (locusMismatch x j) = geneDiversity x j ∧
      sampleVar (locusMismatch x j) = geneDiversity x j * (1 - geneDiversity x j) ∧
      sampleMean (fun z ↦ (mismatchCount x z : ℝ)) = ∑ k, geneDiversity x k ∧
      0 ≤ geneDiversity x j ∧ geneDiversity x j ≤ 1 :=
  ⟨mismatchCount_eq_sum x, sampleMean_locusMismatch x j, sampleVar_locusMismatch x j,
    sampleMean_mismatchCount x, geneDiversity_nonneg x j, geneDiversity_le_one x j⟩

/-! ### Covariance decomposition -/

theorem mismatchCovariance_self (x : Fin n → Fin l → α) (j : Fin l) :
    mismatchCovariance x j j = geneDiversity x j * (1 - geneDiversity x j) := by
  rw [mismatchCovariance, covariance_self, ← sampleVar_eq_variance, sampleVar_locusMismatch]

theorem mismatchCovariance_eq (x : Fin n → Fin l → α) (j k : Fin l) :
    mismatchCovariance x j k = sampleMean (fun z ↦ locusMismatch x j z * locusMismatch x k z) -
      geneDiversity x j * geneDiversity x k := by
  rcases isEmpty_or_nonempty (IsolatePair n) with hP | hP
  · have h : ∀ j, geneDiversity x j = 0 := fun j ↦ by
      rw [← sampleMean_locusMismatch]
      simp [sampleMean_eq_sum_div]
    simp [mismatchCovariance, covariance, expectation, h, sampleMean_eq_sum_div]
  · rw [mismatchCovariance, covariance_eq_sub sum_inv_card_eq_one, ← sampleMean_eq_expectation,
      ← sampleMean_eq_expectation, ← sampleMean_eq_expectation, sampleMean_locusMismatch,
      sampleMean_locusMismatch]

theorem mismatchVariance_eq_sum_sum (x : Fin n → Fin l → α) :
    mismatchVariance x = ∑ j, ∑ k, mismatchCovariance x j k := by
  have hD : (fun z ↦ (mismatchCount x z : ℝ)) =
      fun z ↦ ∑ j ∈ univ, (1 : ℝ) * locusMismatch x j z := by
    funext z
    simp [mismatchCount_eq_sum]
  rw [mismatchVariance, sampleVar_eq_variance, ← covariance_self, hD, covariance_sum_mul_sum]
  simp [mismatchCovariance]

theorem mismatchVariance_eq_add_sum (x : Fin n → Fin l → α) :
    mismatchVariance x =
      expectedMismatchVariance x + ∑ j, ∑ k with k ≠ j, mismatchCovariance x j k := by
  rw [mismatchVariance_eq_sum_sum, expectedMismatchVariance, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [filter_ne', ← mismatchCovariance_self, add_sum_erase _ _ (mem_univ j)]

/-- **Covariance decomposition of the mismatch variance in the index of association.** For a
sample `x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci, let `D_j` be the
indicator that the two isolates of an unordered pair of distinct isolates carry different alleles
at locus `j`, `D` the number of loci at which they differ, and `h_j` the unbiased gene diversity
at locus `j`. Over the `M = n.choose 2` pairs, with divisor `M`, let `V_D` be the variance of `D`
and `Cov(D_j, D_k)` the covariance of `D_j` and `D_k`. Then

`V_D = V_e + ∑_j ∑_{k ≠ j} Cov(D_j, D_k)`, with `V_e = ∑_j h_j * (1 - h_j)`,

and each `Cov(D_j, D_k)` is the fraction of the pairs that differ at both `j` and `k` minus
`h_j * h_k`. So `V_D = V_e` when `Cov(D_j, D_k) = 0` for all `j ≠ k`; for `j ≠ k` and `n ≥ 2`,
`Cov(D_j, D_k) = 0` says that, for a pair drawn uniformly at random, the events of differing at
`j` and at `k` are independent. LIAN compares `V_D` with `V_e`, the variance expected for linkage
equilibrium (Haubold and Hudson 2000; LIAN 3.7 documentation, §1). -/
theorem mismatchVariance_eq_add_sum_mismatchCovariance (x : Fin n → Fin l → α) :
    mismatchVariance x =
        expectedMismatchVariance x + ∑ j, ∑ k with k ≠ j, mismatchCovariance x j k ∧
      ∀ j k, mismatchCovariance x j k =
        sampleMean (fun z ↦ locusMismatch x j z * locusMismatch x k z) -
          geneDiversity x j * geneDiversity x k :=
  ⟨mismatchVariance_eq_add_sum x, mismatchCovariance_eq x⟩

/-! ### The expected variance -/

theorem expectedMismatchVariance_nonneg (x : Fin n → Fin l → α) :
    0 ≤ expectedMismatchVariance x :=
  sum_nonneg fun j _ ↦ mul_nonneg (geneDiversity_nonneg x j)
    (sub_nonneg.2 (geneDiversity_le_one x j))

/-- **Positive expected mismatch variance in the index of association.** For a sample
`x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci, with
`h_j = n / (n - 1) * (1 - ∑_i p_ij ^ 2)` the unbiased gene diversity at locus `j`, the variance
`V_e = ∑_j h_j * (1 - h_j)` expected under linkage equilibrium is positive exactly when some
locus `j` has `0 < h_j < 1`. These are the `h_j` and `V_e` of LIAN (Haubold and Hudson 2000; LIAN
3.7 documentation, §4.2.1 and the listing of `summaryStatistics.c`). -/
theorem expectedMismatchVariance_pos_iff (x : Fin n → Fin l → α) :
    0 < expectedMismatchVariance x ↔ ∃ j, 0 < geneDiversity x j ∧ geneDiversity x j < 1 := by
  rw [expectedMismatchVariance, sum_pos_iff_of_nonneg fun j _ ↦ mul_nonneg
    (geneDiversity_nonneg x j) (sub_nonneg.2 (geneDiversity_le_one x j))]
  simp only [mem_univ, true_and]
  refine exists_congr fun j ↦ ⟨fun h ↦ ?_, fun h ↦ mul_pos h.1 (sub_pos.2 h.2)⟩
  have h0 := geneDiversity_nonneg x j
  have h1 := geneDiversity_le_one x j
  refine ⟨lt_of_le_of_ne h0 fun h' ↦ ?_, lt_of_le_of_ne h1 fun h' ↦ ?_⟩
  · rw [← h', zero_mul] at h
    exact lt_irrefl _ h
  · rw [h', sub_self, mul_zero] at h
    exact lt_irrefl _ h

theorem mismatchVariance_eq_zero (x : Fin n → Fin l → α) (h : expectedMismatchVariance x = 0) :
    mismatchVariance x = 0 := by
  have hj : ∀ j, mismatchCovariance x j j = 0 := by
    intro j
    rw [mismatchCovariance_self]
    exact (sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (geneDiversity_nonneg x j)
      (sub_nonneg.2 (geneDiversity_le_one x j))).1 h j (mem_univ j)
  have hjk : ∀ j k, mismatchCovariance x j k = 0 := by
    intro j k
    have hcs := covariance_sq_le_variance_mul_variance (X := locusMismatch x j)
      (Y := locusMismatch x k)
      (fun _ : IsolatePair n ↦ inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (IsolatePair n))))
    rw [← covariance_self, ← covariance_self] at hcs
    change mismatchCovariance x j k ^ 2 ≤ mismatchCovariance x j j * mismatchCovariance x k k
      at hcs
    rw [hj, hj, mul_zero] at hcs
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm hcs (sq_nonneg _))
  rw [mismatchVariance_eq_sum_sum]
  simp [hjk]

/-! ### The index as a ratio of covariances to variances -/

theorem mismatchVariance_div_sub_one (x : Fin n → Fin l → α)
    (h : expectedMismatchVariance x ≠ 0) :
    mismatchVariance x / expectedMismatchVariance x - 1 =
      (∑ j, ∑ k with k ≠ j, mismatchCovariance x j k) / expectedMismatchVariance x := by
  rw [mismatchVariance_eq_add_sum, add_div, div_self h, add_sub_cancel_left]

theorem standardizedIndexOfAssociation_eq_div (x : Fin n → Fin l → α)
    (h : expectedMismatchVariance x ≠ 0) :
    standardizedIndexOfAssociation x =
      ((∑ j, ∑ k with k ≠ j, mismatchCovariance x j k) / (l * (l - 1))) /
        (expectedMismatchVariance x / l) := by
  have hl : l ≠ 0 := by
    rintro rfl
    exact h (by simp [expectedMismatchVariance])
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl
  rw [standardizedIndexOfAssociation, mismatchVariance_div_sub_one x h]
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · obtain rfl : l = 1 := by omega
    simp
  · have hl1 : (l : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl2
      linarith
    field_simp

theorem standardizedIndexOfAssociation_pos_iff (x : Fin n → Fin l → α)
    (h : expectedMismatchVariance x ≠ 0) (hl : 2 ≤ l) :
    0 < standardizedIndexOfAssociation x ↔ 0 < ∑ j, ∑ k with k ≠ j, mismatchCovariance x j k := by
  have hV : 0 < expectedMismatchVariance x :=
    lt_of_le_of_ne (expectedMismatchVariance_nonneg x) (Ne.symm h)
  have hl1 : 0 < (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  rw [standardizedIndexOfAssociation, mismatchVariance_div_sub_one x h, div_div]
  exact div_pos_iff_of_pos_right (mul_pos hV hl1)

/-- **Standardized index of association as a ratio of mean covariance to mean variance.** For a
sample `x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci with `V_e ≠ 0`, where
`V_e = ∑_j h_j * (1 - h_j)` and `h_j` is the unbiased gene diversity at locus `j`, let
`Cov(D_j, D_k)` be the covariance over the `M = n.choose 2` unordered pairs of distinct isolates,
with divisor `M`, of the indicators `D_j` and `D_k` that the pair differs at loci `j` and `k`, and
let `V_D` be the variance over the pairs, with divisor `M`, of the number of loci at which the pair
differs. Then:

* the unstandardized index is `V_D / V_e - 1 = (∑_j ∑_{k ≠ j} Cov(D_j, D_k)) / V_e`;
* the standardized index `I_A^S = (V_D / V_e - 1) / (l - 1)` is the mean of the `l * (l - 1)`
  covariances `Cov(D_j, D_k)`, `j ≠ k`, divided by the mean `V_e / l` of the `l` variances
  `h_j * (1 - h_j)`: `I_A^S = ((∑_j ∑_{k ≠ j} Cov(D_j, D_k)) / (l * (l - 1))) / (V_e / l)`;
* if `Cov(D_j, D_k) = 0` whenever `j ≠ k`, then `I_A^S = 0`;
* if `l ≥ 2`, then `I_A^S > 0` exactly when `∑_j ∑_{k ≠ j} Cov(D_j, D_k) > 0`.

For `l = 1` both sides of the second identity are `0`, by the convention `t / 0 = 0`. The index
`I_A = V_D / V_e - 1` is that of Maynard Smith et al. (1993, Eq. 3), with their
`h_j = 1 - ∑_i p_ij ^ 2`, without the factor `n / (n - 1)`, in `V_e`; they note that it has
expected value zero if there is no association between loci. The LIAN 3.7 documentation
(§4.2.1) divides it by `l - 1` because it scales with `l - 1`, which it cites to Hudson (1994). -/
theorem standardizedIndexOfAssociation_eq_covariance_ratio (x : Fin n → Fin l → α)
    (h : expectedMismatchVariance x ≠ 0) :
    mismatchVariance x / expectedMismatchVariance x - 1 =
        (∑ j, ∑ k with k ≠ j, mismatchCovariance x j k) / expectedMismatchVariance x ∧
      standardizedIndexOfAssociation x =
        ((∑ j, ∑ k with k ≠ j, mismatchCovariance x j k) / (l * (l - 1))) /
          (expectedMismatchVariance x / l) ∧
      ((∀ j k, j ≠ k → mismatchCovariance x j k = 0) → standardizedIndexOfAssociation x = 0) ∧
      (2 ≤ l → (0 < standardizedIndexOfAssociation x ↔
        0 < ∑ j, ∑ k with k ≠ j, mismatchCovariance x j k)) := by
  refine ⟨mismatchVariance_div_sub_one x h, standardizedIndexOfAssociation_eq_div x h,
    fun h0 ↦ ?_, standardizedIndexOfAssociation_pos_iff x h⟩
  have hC : ∑ j, ∑ k with k ≠ j, mismatchCovariance x j k = 0 :=
    sum_eq_zero fun j _ ↦ sum_eq_zero fun k hk ↦ h0 j k (Ne.symm (mem_filter.1 hk).2)
  rw [standardizedIndexOfAssociation, mismatchVariance_div_sub_one x h, hC, zero_div, zero_div]

/-! ### Permuting the alleles at each locus -/

-- The sample whose isolate `a` carries allele `x (σ j a) j` at locus `j`: the alleles at each
-- locus `j` permuted among the isolates by `σ j`.
def permuteAlleles (x : Fin n → Fin l → α) (σ : Fin l → Equiv.Perm (Fin n)) :
    Fin n → Fin l → α :=
  fun a j ↦ x (σ j a) j

-- The permutation of the pairs induced by a permutation `τ` of the isolates.
def pairPerm (τ : Equiv.Perm (Fin n)) : Equiv.Perm (IsolatePair n) where
  toFun z := ⟨z.1.map τ, fun h ↦ z.2 ((Sym2.isDiag_map τ.injective).1 h)⟩
  invFun z := ⟨z.1.map τ.symm, fun h ↦ z.2 ((Sym2.isDiag_map τ.symm.injective).1 h)⟩
  left_inv z := Subtype.ext (by simp [Sym2.map_map])
  right_inv z := Subtype.ext (by simp [Sym2.map_map])

@[simp]
theorem coe_pairPerm_apply (τ : Equiv.Perm (Fin n)) (z : IsolatePair n) :
    (pairPerm τ z).1 = z.1.map τ :=
  rfl

theorem pairPerm_mul (τ π : Equiv.Perm (Fin n)) (z : IsolatePair n) :
    pairPerm (τ * π) z = pairPerm τ (pairPerm π z) :=
  Subtype.ext (by simp [Sym2.map_map, Equiv.Perm.coe_mul])

-- The permutations of the isolates act transitively on the pairs.
theorem exists_pairPerm_eq (z w : IsolatePair n) : ∃ π, pairPerm π z = w := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨w, hw⟩ := w
  induction z using Sym2.ind with
  | _ a b =>
  induction w using Sym2.ind with
  | _ u v =>
  have hab : a ≠ b := by simpa using hz
  have huv : u ≠ v := by simpa using hw
  have hcu : u ≠ Equiv.swap a u b := by
    intro h
    apply hab
    apply (Equiv.swap a u).injective
    rw [Equiv.swap_apply_left]
    exact h
  refine ⟨Equiv.swap (Equiv.swap a u b) v * Equiv.swap a u, Subtype.ext ?_⟩
  simp only [coe_pairPerm_apply, Sym2.map_mk, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hcu huv]

-- Summed over the permutations `τ` of the isolates, `f` at the image of a pair under `τ` is `n!`
-- times the mean of `f` over the pairs.
theorem sum_pairPerm (f : IsolatePair n → ℝ) (z : IsolatePair n) :
    ∑ τ : Equiv.Perm (Fin n), f (pairPerm τ z) = n.factorial * sampleMean f := by
  have : Nonempty (IsolatePair n) := ⟨z⟩
  have hconst : ∀ w, ∑ τ : Equiv.Perm (Fin n), f (pairPerm τ w) = ∑ τ, f (pairPerm τ z) := by
    intro w
    obtain ⟨π, rfl⟩ := exists_pairPerm_eq z w
    simp_rw [← pairPerm_mul]
    exact Equiv.sum_comp (Equiv.mulRight π) (fun τ ↦ f (pairPerm τ z))
  have htot : ∑ w, ∑ τ : Equiv.Perm (Fin n), f (pairPerm τ w) = n.factorial * ∑ w, f w := by
    rw [sum_comm]
    simp_rw [Equiv.sum_comp (pairPerm _) f]
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hconst, sum_const, card_univ, nsmul_eq_mul] at htot
  have hM : (Fintype.card (IsolatePair n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sampleMean_eq_sum_div, mul_div_assoc', ← htot]
  field_simp

theorem locusMismatch_permuteAlleles (x : Fin n → Fin l → α) (σ : Fin l → Equiv.Perm (Fin n))
    (j : Fin l) (z : IsolatePair n) :
    locusMismatch (permuteAlleles x σ) j z = locusMismatch x j (pairPerm (σ j) z) := by
  obtain ⟨z, hz⟩ := z
  induction z using Sym2.ind with
  | _ a b => rfl

theorem geneDiversity_permuteAlleles (x : Fin n → Fin l → α) (σ : Fin l → Equiv.Perm (Fin n))
    (j : Fin l) : geneDiversity (permuteAlleles x σ) j = geneDiversity x j := by
  rw [← sampleMean_locusMismatch, ← sampleMean_locusMismatch, sampleMean_eq_sum_div,
    sampleMean_eq_sum_div]
  simp_rw [locusMismatch_permuteAlleles]
  rw [Equiv.sum_comp (pairPerm (σ j)) (locusMismatch x j)]

theorem expectedMismatchVariance_permuteAlleles (x : Fin n → Fin l → α)
    (σ : Fin l → Equiv.Perm (Fin n)) :
    expectedMismatchVariance (permuteAlleles x σ) = expectedMismatchVariance x := by
  simp only [expectedMismatchVariance, geneDiversity_permuteAlleles]

private theorem expectation_expectation_comm {β γ : Type*} [Fintype β] [Fintype γ]
    (p : β → ℝ) (r : γ → ℝ) (g : β → γ → ℝ) :
    expectation p (fun b ↦ expectation r (g b)) =
      expectation r (fun c ↦ expectation p (fun b ↦ g b c)) := by
  simp only [expectation, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun c _ ↦ sum_congr rfl fun b _ ↦ by ring

theorem sum_mismatchVariance_permuteAlleles (x : Fin n → Fin l → α) :
    (∑ σ : Fin l → Equiv.Perm (Fin n), mismatchVariance (permuteAlleles x σ)) /
      (n.factorial : ℝ) ^ l = expectedMismatchVariance x := by
  rcases isEmpty_or_nonempty (IsolatePair n) with hP | hP
  · have h0 : ∀ y : Fin n → Fin l → α, mismatchVariance y = 0 := fun y ↦ by
      simp [mismatchVariance, sampleVar]
    have h1 : ∀ j, geneDiversity x j = 0 := fun j ↦ by
      rw [← sampleMean_locusMismatch]
      simp [sampleMean_eq_sum_div]
    simp [h0, expectedMismatchVariance, h1]
  -- The uniform weight on the permutations of the isolates, and its product over the loci.
  let q : Equiv.Perm (Fin n) → ℝ := fun _ ↦ ((n.factorial : ℕ) : ℝ)⁻¹
  have hq : ∑ τ, q τ = 1 := by
    simp [q, Fintype.card_perm, Nat.factorial_ne_zero]
  have hQ : ∀ f : (Fin l → Equiv.Perm (Fin n)) → ℝ,
      (∑ σ, f σ) / (n.factorial : ℝ) ^ l = expectation (fun σ ↦ ∏ m, q (σ m)) f := by
    intro f
    simp [expectation, q, prod_const, ← mul_sum, div_eq_inv_mul]
  have hEq : ∀ (f : IsolatePair n → ℝ) (z : IsolatePair n),
      expectation q (fun τ ↦ f (pairPerm τ z)) = sampleMean f := by
    intro f z
    rw [expectation]
    simp only [q, ← mul_sum, sum_pairPerm]
    field_simp
  rw [hQ]
  simp_rw [mismatchVariance_eq_sum_sum]
  rw [expectation_sum]
  simp_rw [expectation_sum]
  rw [expectedMismatchVariance]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← add_sum_erase _ _ (mem_univ j)]
  have hdiag : expectation (fun σ ↦ ∏ m, q (σ m))
      (fun σ ↦ mismatchCovariance (permuteAlleles x σ) j j) =
      geneDiversity x j * (1 - geneDiversity x j) := by
    simp_rw [mismatchCovariance_self, geneDiversity_permuteAlleles]
    exact expectation_const (sum_pi_prod_eq_one hq) _
  have hoff : ∀ k ∈ univ.erase j, expectation (fun σ ↦ ∏ m, q (σ m))
      (fun σ ↦ mismatchCovariance (permuteAlleles x σ) j k) = 0 := by
    intro k hk
    have hjk : j ≠ k := (ne_of_mem_erase hk).symm
    simp_rw [mismatchCovariance_eq, geneDiversity_permuteAlleles]
    rw [expectation_sub, expectation_const (sum_pi_prod_eq_one hq), sub_eq_zero]
    simp_rw [sampleMean_eq_expectation]
    have hfun : (fun σ : Fin l → Equiv.Perm (Fin n) ↦
        expectation (fun _ : IsolatePair n ↦ (Fintype.card (IsolatePair n) : ℝ)⁻¹)
          fun z ↦ locusMismatch (permuteAlleles x σ) j z *
            locusMismatch (permuteAlleles x σ) k z) =
        fun σ ↦ expectation (fun _ : IsolatePair n ↦ (Fintype.card (IsolatePair n) : ℝ)⁻¹)
          fun z ↦ locusMismatch x j (pairPerm (σ j) z) * locusMismatch x k (pairPerm (σ k) z) := by
      funext σ
      congr 1
      funext z
      rw [locusMismatch_permuteAlleles, locusMismatch_permuteAlleles]
    have hprod : ∀ c : IsolatePair n,
        expectation (fun σ : Fin l → Equiv.Perm (Fin n) ↦ ∏ m, q (σ m))
          (fun b ↦ locusMismatch x j (pairPerm (b j) c) * locusMismatch x k (pairPerm (b k) c)) =
        geneDiversity x j * geneDiversity x k := by
      intro c
      rw [expectation_pi_eval_mul_eval hq hjk (fun τ ↦ locusMismatch x j (pairPerm τ c))
        (fun τ ↦ locusMismatch x k (pairPerm τ c)), hEq, hEq, sampleMean_locusMismatch,
        sampleMean_locusMismatch]
    rw [hfun, expectation_expectation_comm]
    simp_rw [hprod]
    exact expectation_const sum_inv_card_eq_one _
  rw [hdiag, sum_eq_zero hoff, add_zero]

theorem sum_standardizedIndexOfAssociation_permuteAlleles (x : Fin n → Fin l → α)
    (h : expectedMismatchVariance x ≠ 0) :
    (∑ σ : Fin l → Equiv.Perm (Fin n), standardizedIndexOfAssociation (permuteAlleles x σ)) /
      (n.factorial : ℝ) ^ l = 0 := by
  have hN : (n.factorial : ℝ) ^ l ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
  have hcard : ∑ _σ : Fin l → Equiv.Perm (Fin n), (1 : ℝ) = (n.factorial : ℝ) ^ l := by
    simp [Fintype.card_perm]
  simp_rw [standardizedIndexOfAssociation, expectedMismatchVariance_permuteAlleles]
  rw [← sum_div, sum_sub_distrib, ← sum_div, hcard, div_right_comm, sub_div, div_self hN,
    div_right_comm _ (expectedMismatchVariance x), sum_mismatchVariance_permuteAlleles,
    div_self h, sub_self, zero_div]

/-- **Permutation mean of the mismatch variance in the index of association.** For a sample
`x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci and a permutation `σ j` of the
isolates for each locus `j`, let `x^σ` be the sample whose isolate `a` carries allele
`x (σ j a) j` at locus `j`: the alleles are permuted among the isolates independently at each
locus. Then:

* the unbiased gene diversity `h_j = n / (n - 1) * (1 - ∑_i p_ij ^ 2)` at each locus `j`, and so
  `V_e = ∑_j h_j * (1 - h_j)`, are the same for `x^σ` as for `x`;
* averaged over the `(n!) ^ l` choices of `σ`, the variance `V_D` of the number of loci at which
  the isolates of a pair of `x^σ` differ, over the `M = n.choose 2` unordered pairs of distinct
  isolates with divisor `M`, is exactly `V_e`;
* if `V_e ≠ 0`, the average over the `(n!) ^ l` choices of `σ` of the standardized index of
  association `I_A^S = (V_D / V_e - 1) / (l - 1)` of `x^σ` is `0`.

LIAN's Monte Carlo test of linkage equilibrium compares `V_D` with its values on such permuted
samples (Haubold and Hudson 2000; LIAN 3.7 documentation, §3.1). -/
theorem mismatchVariance_permutation_mean (x : Fin n → Fin l → α) :
    (∀ σ j, geneDiversity (permuteAlleles x σ) j = geneDiversity x j) ∧
      (∀ σ, expectedMismatchVariance (permuteAlleles x σ) = expectedMismatchVariance x) ∧
      (∑ σ : Fin l → Equiv.Perm (Fin n), mismatchVariance (permuteAlleles x σ)) /
          (n.factorial : ℝ) ^ l = expectedMismatchVariance x ∧
      (expectedMismatchVariance x ≠ 0 →
        (∑ σ : Fin l → Equiv.Perm (Fin n),
            standardizedIndexOfAssociation (permuteAlleles x σ)) / (n.factorial : ℝ) ^ l = 0) :=
  ⟨geneDiversity_permuteAlleles x, expectedMismatchVariance_permuteAlleles x,
    sum_mismatchVariance_permuteAlleles x, sum_standardizedIndexOfAssociation_permuteAlleles x⟩

end Domains.Biology.PopulationGenetics.IndexOfAssociation
