/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.ReadGenotypeLikelihood
public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.Quantile
public import MathlibExt.Probability.Statistics.MidpointMedian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Admixture-constrained likelihood-ratio test for selection

Mathieson et al. (2015) scan the genome for SNPs whose present-day allele frequencies cannot be
explained by mixing ancient source populations. At one biallelic SNP there are `B` ancient source
populations and `A` present-day populations. The data `D` of one population (`SiteData`) are the
number `X` of reference alleles among the `2N` chromosomes of `N` individuals with hard genotype
calls and, for each of `M` further individuals, its read depth `T_i` and its number `R_i` of
reference reads. With a per-read error probability `ε`, `siteLikelihood ε D p` is the likelihood
`L(p; D)` of the population reference-allele frequency `p`
(`ReadGenotypeLikelihood.observedLaw_likelihood`), and `siteLogLikelihood ε D p` is
`ℓ(p; D) = log L(p; D)`.

The present-day frequencies are modelled as mixtures `p_mod = C p_anc` of the ancient ones, for an
`A × B` matrix `C` of mixture proportions. The joint log-likelihood of `p̄ = (p_anc, p_mod)` is
`ℓ(p̄; D̄) = ∑_j ℓ(p_j; D_j)` (`jointLogLikelihood`). The test of `H₀ : p_mod = C p_anc`
(`admixtureNull C`) against unconstrained present-day frequencies uses the statistic
`Λ = 2 (sup_{H₁} ℓ - sup_{H₀} ℓ)`, referred to `χ²_A`; `admixtureLRTStatistic` defines it through
the maximal likelihoods (see the implementation notes). Genomic control
divides the statistics by `λ = median(Λ_s : s ∈ S) / m_A` (`genomicControlFactor`), the median of
the statistics of a reference set `S` of SNPs over the median `m_A` of `χ²_A`, so that the
corrected statistics of `S` have median `m_A`; `admixtureScanPValue` is the corrected p-value
`P(χ²_A > Λ_s / λ)` of a SNP `s`.

## Main definitions

* `SiteData`, `SiteData.Feasible`: the data of one population at one SNP, and the condition
  `X ≤ 2N`, `R_i ≤ T_i` under which they have positive probability at some frequency (at
  `p = 1/2`).
* `siteLikelihood`, `siteLogLikelihood`, `jointLikelihood`, `jointLogLikelihood`: the likelihoods.
* `admixtureNull C`: the frequencies of the null hypothesis `p_mod = C p_anc`.
* `admixtureLRTStatistic`: the likelihood-ratio statistic `Λ`.
* `genomicControlFactor`, `admixtureScanPValue`: the genomic-control factor and the corrected
  `χ²_A` p-value.

## Main results

* `exists_admixtureLRTStatistic_eq`: when every row of `C` sums to `1` and the data of every
  population are feasible, the joint likelihood attains its maximum over all frequencies and over
  `H₀`, the maximum over `H₀` is positive, and `Λ` is twice the difference of the log-likelihoods
  at the two maximizers.
* `admixtureLRTStatistic_nonneg`: `Λ ≥ 0` when every row of `C` sums to `1`.
* `midpointMedian_div_genomicControlFactor`: if `λ ≠ 0`, the corrected statistics of `S` have
  median `m_A`, which is a median of `χ²_A` for `A > 0`
  (`ProbabilityTheory.isMedian_chiSquareMeasure_cdfQuantile_half`).

## Implementation notes

Allele frequencies lie in the unit interval `I`. Lean's logarithm has `log 0 = 0`, so a supremum of
`ℓ` would count a frequency of likelihood `0` as a log-likelihood `0`. `Λ` is therefore defined
from the suprema of the joint likelihood `L(p̄; D̄) = ∏_j L(p_j; D_j)`, as
`2 (log sup_{H₁} L - log sup_{H₀} L)`; `exists_admixtureLRTStatistic_eq` identifies it with the
log-likelihood difference of the maximum-likelihood frequencies, and `jointLogLikelihood_eq_log`
shows `ℓ(p̄; D̄) = log L(p̄; D̄)` where `L(p̄; D̄) > 0`. The median of the statistics is the
midpoint median `Multiset.midpointMedian`, and `m_A` is the `1/2`-quantile of `χ²_A`. With one
degree of freedom, `genomicControlFactor 1` is the median ratio
`GenomicControlInflationFactor.medianRatio` of the `χ²₁` genomic control, whose divisor
`(Φ⁻¹(3/4))²` is the unique median of `χ²₁` (`ProbabilityTheory.isMedian_chiSquareMeasure_one_iff`),
and `midpointMedian_div_genomicControlFactor` extends `midpointMedian_div_medianRatio` to `χ²_A`.

Supporting public lemmas: `siteLikelihood_nonneg`, `jointLikelihood_nonneg`,
`continuous_jointLikelihood` and `isClosed_admixtureNull`, which give the maxima by compactness.

## References

* I. Mathieson, I. Lazaridis, N. Rohland et al., *Genome-wide patterns of selection in 230 ancient
  Eurasians*, Nature 528 (2015), 499–503, <https://doi.org/10.1038/nature16152>, Methods,
  "Genome-wide scan for selection".
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval
open Domains.Biology.StatisticalGenetics.ReadGenotypeLikelihood

namespace Domains.Biology.StatisticalGenetics.AdmixtureSelectionScan

variable {A B : ℕ}

/-! ### The data and the likelihoods -/

/-- **Data of one population at one SNP** (Mathieson et al. 2015). At a biallelic SNP, `calls`
individuals have hard genotype calls carrying `refCount` reference alleles among their
`2 * calls` chromosomes, and each of `readIndividuals` further individuals `i` has only sequence
reads: `refReads i` of its `depth i` reads show the reference allele.

Source: I. Mathieson, I. Lazaridis, N. Rohland et al., "Genome-wide patterns of selection in 230
ancient Eurasians", Nature 528 (2015), 499–503, Methods, "Genome-wide scan for selection" (the
data `D = {X, N, R̄, T̄}` of a population). -/
structure SiteData where
  /-- The number `N` of individuals with hard genotype calls. -/
  calls : ℕ
  /-- The number `X` of reference alleles among their `2N` chromosomes. -/
  refCount : ℕ
  /-- The number `M` of individuals with only sequence reads. -/
  readIndividuals : ℕ
  /-- The read depth `T_i` of each of them. -/
  depth : Fin readIndividuals → ℕ
  /-- The number `R_i` of reads of each of them that show the reference allele. -/
  refReads : Fin readIndividuals → ℕ

/-- **Feasible population data.** The data `D` of a population at one SNP are feasible when the
reference-allele count of the called individuals is at most the number of their chromosomes,
`X ≤ 2N`, and every read-only individual has at most as many reference reads as reads,
`R_i ≤ T_i`.

Source: derived here, for the data `D = {X, N, R̄, T̄}` of I. Mathieson, I. Lazaridis, N. Rohland
et al., "Genome-wide patterns of selection in 230 ancient Eurasians", Nature 528 (2015), 499–503,
Methods, "Genome-wide scan for selection", which states no such condition. -/
def SiteData.Feasible (D : SiteData) : Prop :=
  D.refCount ≤ 2 * D.calls ∧ ∀ i, D.refReads i ≤ D.depth i

/-- **Likelihood of a population allele frequency at one SNP** (Mathieson et al. 2015). For a
per-read error probability `ε`, the data `D` of a population and a reference-allele frequency
`p ∈ [0, 1]`, `siteLikelihood ε D p` is the probability of the data under Hardy–Weinberg
proportions, `ReadGenotypeLikelihood.observedLaw`, at fixed read depths:
`L(p; D) = B(X, 2N, p) ∏_i {p² B(R_i, T_i, 1 - ε) + 2p(1 - p) B(R_i, T_i, 1/2) +
(1 - p)² B(R_i, T_i, ε)}`, with `B(k, n, q) = (n choose k) q^k (1 - q)^(n - k)`
(`ReadGenotypeLikelihood.observedLaw_likelihood`).

Source: I. Mathieson, I. Lazaridis, N. Rohland et al., "Genome-wide patterns of selection in 230
ancient Eurasians", Nature 528 (2015), 499–503, Methods, "Genome-wide scan for selection". -/
def siteLikelihood (ε : I) (D : SiteData) (p : I) : ℝ :=
  (observedLaw p ε D.calls D.depth).real {(D.refCount, D.refReads)}

/-- **Log-likelihood of a population allele frequency at one SNP** (Mathieson et al. 2015):
`ℓ(p; D) = log L(p; D)`, the natural logarithm of `siteLikelihood ε D p`, with Lean's convention
`log 0 = 0`.

Source: I. Mathieson, I. Lazaridis, N. Rohland et al., "Genome-wide patterns of selection in 230
ancient Eurasians", Nature 528 (2015), 499–503, Methods, "Genome-wide scan for selection". -/
def siteLogLikelihood (ε : I) (D : SiteData) (p : I) : ℝ :=
  Real.log (siteLikelihood ε D p)

/-- **Joint likelihood of ancient and present-day allele frequencies.** For `B` ancient source
populations with data `Danc j` and `A` present-day populations with data `Dmod i`, the joint
likelihood of the frequencies `p̄ = (p_anc, p_mod)` is the product
`∏_j L(p_anc j; Danc j) * ∏_i L(p_mod i; Dmod i)` of the likelihoods `siteLikelihood ε` of the
populations.

Source: I. Mathieson, I. Lazaridis, N. Rohland et al., "Genome-wide patterns of selection in 230
ancient Eurasians", Nature 528 (2015), 499–503, Methods, "Genome-wide scan for selection" (the
likelihood whose logarithm is the joint log-likelihood). -/
def jointLikelihood (ε : I) (Danc : Fin B → SiteData) (Dmod : Fin A → SiteData)
    (q : (Fin B → I) × (Fin A → I)) : ℝ :=
  (∏ j, siteLikelihood ε (Danc j) (q.1 j)) * ∏ i, siteLikelihood ε (Dmod i) (q.2 i)

/-- **Joint log-likelihood of ancient and present-day allele frequencies** (Mathieson et al.
2015). For `B` ancient source populations with data `Danc j` and `A` present-day populations with
data `Dmod i`, the log-likelihood of the frequencies `p̄ = (p_anc, p_mod)` is the sum of the
log-likelihoods `siteLogLikelihood ε` of the populations,
`ℓ(p̄; D̄) = ∑_j ℓ(p_anc j; Danc j) + ∑_i ℓ(p_mod i; Dmod i)`.

Source: I. Mathieson, I. Lazaridis, N. Rohland et al., "Genome-wide patterns of selection in 230
ancient Eurasians", Nature 528 (2015), 499–503, Methods, "Genome-wide scan for selection". -/
def jointLogLikelihood (ε : I) (Danc : Fin B → SiteData) (Dmod : Fin A → SiteData)
    (q : (Fin B → I) × (Fin A → I)) : ℝ :=
  ∑ j, siteLogLikelihood ε (Danc j) (q.1 j) + ∑ i, siteLogLikelihood ε (Dmod i) (q.2 i)

/-! ### The test -/

/-- **The admixture null hypothesis** (Mathieson et al. 2015). For an `A × B` real matrix `C` of
mixture proportions, the null hypothesis `H₀ : p_mod = C p_anc` is the set of the frequencies
`p̄ = (p_anc, p_mod)` of the `B` ancient and `A` present-day populations with
`p_mod i = ∑_j C i j * p_anc j` for every `i`. In the source each row of `C` sums to `1`; the
definition accepts every real matrix.

Source: I. Mathieson, I. Lazaridis, N. Rohland et al., "Genome-wide patterns of selection in 230
ancient Eurasians", Nature 528 (2015), 499–503, Methods, "Genome-wide scan for selection". -/
def admixtureNull (C : Matrix (Fin A) (Fin B) ℝ) : Set ((Fin B → I) × (Fin A → I)) :=
  {q | ∀ i, (q.2 i : ℝ) = ∑ j, C i j * q.1 j}

/-- **Admixture-constrained likelihood-ratio statistic** (Mathieson et al. 2015). For a per-read
error probability `ε`, an `A × B` matrix `C` of mixture proportions and the data `Danc` of `B`
ancient and `Dmod` of `A` present-day populations at one SNP,
`Λ = 2 (log sup_{H₁} L - log sup_{H₀} L)`, where `L` is the joint likelihood `jointLikelihood`,
`H₁` is the set of all frequencies (unconstrained present-day frequencies) and `H₀` is
`admixtureNull C`; the suprema are `sSup` in `ℝ`, and `log` is the natural logarithm with
`log 0 = 0`.

Source: I. Mathieson, I. Lazaridis, N. Rohland et al., "Genome-wide patterns of selection in 230
ancient Eurasians", Nature 528 (2015), 499–503, Methods, "Genome-wide scan for selection" (twice
the difference of the maximal log-likelihoods of the unconstrained and constrained models). -/
def admixtureLRTStatistic (ε : I) (C : Matrix (Fin A) (Fin B) ℝ) (Danc : Fin B → SiteData)
    (Dmod : Fin A → SiteData) : ℝ :=
  2 * (Real.log (sSup (Set.range (jointLikelihood ε Danc Dmod))) -
    Real.log (sSup (jointLikelihood ε Danc Dmod '' admixtureNull C)))

/-- **Genomic-control factor for `χ²_A` statistics** (Mathieson et al. 2015). For a finite set `S`
of SNPs and statistics `Λ s`, `λ = median(Λ s : s ∈ S) / m_A`, where the median is the midpoint
median `Multiset.midpointMedian` (the middle value for an odd number of SNPs, the average of the
two middle values for an even number, and `0` for no SNPs) and `m_A` is the `1/2`-quantile
`cdfQuantile (chiSquareMeasure A) (1 / 2)` of `χ²_A`; Lean's `x / 0 = 0` applies.

Source: I. Mathieson, I. Lazaridis, N. Rohland et al., "Genome-wide patterns of selection in 230
ancient Eurasians", Nature 528 (2015), 499–503, Methods, "Genome-wide scan for selection" (the
constant by which all test statistics are divided, estimated from the SNPs outside the potentially
functional set). -/
def genomicControlFactor (A : ℕ) {ι : Type*} (S : Finset ι) (Λ : ι → ℝ) : ℝ :=
  (S.val.map Λ).midpointMedian / cdfQuantile (chiSquareMeasure A) (1 / 2)

/-- **Genomic-control p-value of the admixture selection scan** (Mathieson et al. 2015). The SNPs
`s` of a type `ι` carry the data `D s` of `B` ancient and `A` present-day populations, with the
statistics `Λ_s = admixtureLRTStatistic ε C (D s).1 (D s).2`. For a finite reference set `S` of
SNPs with genomic-control factor `λ = genomicControlFactor A S Λ`, the p-value of `s` is
`P(χ²_A > Λ_s / λ)`, the survival function `chiSquareSurvival A` at the corrected statistic, as a
real number; Lean's `x / 0 = 0` applies, and `χ²_0` is the zero measure.

Source: I. Mathieson, I. Lazaridis, N. Rohland et al., "Genome-wide patterns of selection in 230
ancient Eurasians", Nature 528 (2015), 499–503, Methods, "Genome-wide scan for selection" (the
`χ²_A` p-value after the genomic control correction). -/
def admixtureScanPValue (ε : I) (C : Matrix (Fin A) (Fin B) ℝ) {ι : Type*}
    (D : ι → (Fin B → SiteData) × (Fin A → SiteData)) (S : Finset ι) (s : ι) : ℝ :=
  (chiSquareSurvival A (admixtureLRTStatistic ε C (D s).1 (D s).2 /
    genomicControlFactor A S fun s' => admixtureLRTStatistic ε C (D s').1 (D s').2)).toReal

/-! ### Properties of the likelihoods -/

theorem siteLikelihood_nonneg (ε : I) (D : SiteData) (p : I) : 0 ≤ siteLikelihood ε D p :=
  measureReal_nonneg

theorem jointLikelihood_nonneg (ε : I) (Danc : Fin B → SiteData) (Dmod : Fin A → SiteData)
    (q : (Fin B → I) × (Fin A → I)) : 0 ≤ jointLikelihood ε Danc Dmod q :=
  mul_nonneg (prod_nonneg fun _ _ => siteLikelihood_nonneg ε _ _)
    (prod_nonneg fun _ _ => siteLikelihood_nonneg ε _ _)

/-- **Infeasible data have likelihood zero.** If the data `D` of a population are not feasible
(`X > 2N`, or `R_i > T_i` for some read-only individual), then `L(p; D) = 0` for every error
probability `ε` and every frequency `p`.

Source: derived here. -/
theorem siteLikelihood_eq_zero_of_not_feasible (ε : I) {D : SiteData} (hD : ¬D.Feasible)
    (p : I) : siteLikelihood ε D p = 0 := by
  rw [siteLikelihood, observedLaw_likelihood]
  simp only [SiteData.Feasible, not_and_or, not_le, not_forall] at hD
  rcases hD with hx | ⟨i, hi⟩
  · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hx]
    simp
  · rw [prod_eq_zero (mem_univ i), mul_zero]
    simp [binomial_real_singleton, Nat.choose_eq_zero_of_lt hi]

private theorem binomial_half_pos {t r : ℕ} (h : r ≤ t) : 0 < (binomial t half).real {r} := by
  rw [binomial_real_singleton]
  have hh : ((half : I) : ℝ) = 1 / 2 := rfl
  rw [hh]
  exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos h) (by positivity)) (by norm_num)

-- Feasible data have positive likelihood at the frequency `1/2`, for every error probability.
private theorem siteLikelihood_half_pos (ε : I) {D : SiteData} (hD : D.Feasible) :
    0 < siteLikelihood ε D half := by
  rw [siteLikelihood, observedLaw_likelihood]
  refine mul_pos (binomial_half_pos hD.1) (prod_pos fun i _ => ?_)
  have h1 : 0 ≤ (binomial (D.depth i) (unitInterval.symm ε)).real {D.refReads i} :=
    measureReal_nonneg
  have h2 := binomial_half_pos (hD.2 i)
  have h3 : 0 ≤ (binomial (D.depth i) ε).real {D.refReads i} := measureReal_nonneg
  have hh : ((half : I) : ℝ) = 1 / 2 := rfl
  rw [hh]
  nlinarith

private theorem jointLikelihood_half_pos (ε : I) {Danc : Fin B → SiteData}
    {Dmod : Fin A → SiteData} (hanc : ∀ j, (Danc j).Feasible) (hmod : ∀ i, (Dmod i).Feasible) :
    0 < jointLikelihood ε Danc Dmod (fun _ => half, fun _ => half) :=
  mul_pos (prod_pos fun j _ => siteLikelihood_half_pos ε (hanc j))
    (prod_pos fun i _ => siteLikelihood_half_pos ε (hmod i))

/-- **The joint log-likelihood is the logarithm of the joint likelihood** at all frequencies `p̄`
where the joint likelihood is positive: `ℓ(p̄; D̄) = log L(p̄; D̄)`.

Source: derived here. -/
theorem jointLogLikelihood_eq_log {ε : I} {Danc : Fin B → SiteData} {Dmod : Fin A → SiteData}
    {q : (Fin B → I) × (Fin A → I)} (h : 0 < jointLikelihood ε Danc Dmod q) :
    jointLogLikelihood ε Danc Dmod q = Real.log (jointLikelihood ε Danc Dmod q) := by
  have hne := h.ne'
  rw [jointLikelihood] at hne ⊢
  have h₁ := left_ne_zero_of_mul hne
  have h₂ := right_ne_zero_of_mul hne
  rw [Real.log_mul h₁ h₂, Real.log_prod (fun j _ => prod_ne_zero_iff.1 h₁ j (mem_univ _)),
    Real.log_prod (fun i _ => prod_ne_zero_iff.1 h₂ i (mem_univ _))]
  rfl

theorem continuous_jointLikelihood (ε : I) (Danc : Fin B → SiteData) (Dmod : Fin A → SiteData) :
    Continuous (jointLikelihood ε Danc Dmod) := by
  unfold jointLikelihood siteLikelihood
  refine (continuous_finsetProd _ fun j _ => ?_).mul (continuous_finsetProd _ fun i _ => ?_)
  · exact (continuous_likelihood ε _ _ _ _).comp ((continuous_apply j).comp continuous_fst)
  · exact (continuous_likelihood ε _ _ _ _).comp ((continuous_apply i).comp continuous_snd)

theorem isClosed_admixtureNull (C : Matrix (Fin A) (Fin B) ℝ) : IsClosed (admixtureNull C) := by
  have h : admixtureNull C =
      ⋂ i, {q : (Fin B → I) × (Fin A → I) | (q.2 i : ℝ) = ∑ j, C i j * q.1 j} := by
    ext q
    simp [admixtureNull]
  rw [h]
  exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)

/-- **Equal frequencies satisfy the admixture null hypothesis.** If every row of the `A × B`
matrix `C` sums to `1`, then the frequencies with every ancient and every present-day frequency
equal to `1/2` lie in `H₀ = admixtureNull C`.

Source: derived here. -/
theorem half_mem_admixtureNull {C : Matrix (Fin A) (Fin B) ℝ} (hC : ∀ i, ∑ j, C i j = 1) :
    ((fun _ => half, fun _ => half) : (Fin B → I) × (Fin A → I)) ∈ admixtureNull C := by
  intro i
  simp only
  rw [← sum_mul, hC i, one_mul]

/-! ### The statistic -/

/-- **The likelihood-ratio statistic is twice a difference of maximal log-likelihoods.** Let the
rows of the `A × B` matrix `C` sum to `1` and let the data of all the ancient and present-day
populations be feasible. Then there are frequencies `q₁` maximizing the joint likelihood over all
frequencies and `q₀ ∈ H₀ = admixtureNull C` maximizing it over `H₀`, the maximum over `H₀` is
positive, and `Λ = 2 (ℓ(q₁) - ℓ(q₀))` for the joint log-likelihood `ℓ`.

Source: derived here, for the test of I. Mathieson, I. Lazaridis, N. Rohland et al.,
"Genome-wide patterns of selection in 230 ancient Eurasians", Nature 528 (2015), 499–503,
Methods, "Genome-wide scan for selection", which maximizes the likelihood in both models and
takes twice the difference in log-likelihood. -/
theorem exists_admixtureLRTStatistic_eq (ε : I) {C : Matrix (Fin A) (Fin B) ℝ}
    (hC : ∀ i, ∑ j, C i j = 1) {Danc : Fin B → SiteData} {Dmod : Fin A → SiteData}
    (hanc : ∀ j, (Danc j).Feasible) (hmod : ∀ i, (Dmod i).Feasible) :
    ∃ q₁, ∃ q₀ ∈ admixtureNull C,
      (∀ q, jointLikelihood ε Danc Dmod q ≤ jointLikelihood ε Danc Dmod q₁) ∧
      (∀ q ∈ admixtureNull C, jointLikelihood ε Danc Dmod q ≤ jointLikelihood ε Danc Dmod q₀) ∧
      0 < jointLikelihood ε Danc Dmod q₀ ∧
      admixtureLRTStatistic ε C Danc Dmod =
        2 * (jointLogLikelihood ε Danc Dmod q₁ - jointLogLikelihood ε Danc Dmod q₀) := by
  have hcont := continuous_jointLikelihood ε Danc Dmod
  obtain ⟨q₁, -, hq₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have hhalf := half_mem_admixtureNull hC
  obtain ⟨q₀, hq₀mem, hq₀⟩ :=
    (isClosed_admixtureNull C).isCompact.exists_isMaxOn ⟨_, hhalf⟩ hcont.continuousOn
  have hle₁ : ∀ q, jointLikelihood ε Danc Dmod q ≤ jointLikelihood ε Danc Dmod q₁ :=
    fun q => isMaxOn_iff.1 hq₁ q (Set.mem_univ q)
  have hle₀ : ∀ q ∈ admixtureNull C,
      jointLikelihood ε Danc Dmod q ≤ jointLikelihood ε Danc Dmod q₀ :=
    fun q hq => isMaxOn_iff.1 hq₀ q hq
  have hpos : 0 < jointLikelihood ε Danc Dmod q₀ :=
    (jointLikelihood_half_pos ε hanc hmod).trans_le (hle₀ _ hhalf)
  have h₁ : sSup (Set.range (jointLikelihood ε Danc Dmod)) = jointLikelihood ε Danc Dmod q₁ :=
    IsGreatest.csSup_eq ⟨⟨q₁, rfl⟩, by rintro _ ⟨q, rfl⟩; exact hle₁ q⟩
  have h₀ : sSup (jointLikelihood ε Danc Dmod '' admixtureNull C) =
      jointLikelihood ε Danc Dmod q₀ :=
    IsGreatest.csSup_eq ⟨⟨q₀, hq₀mem, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hle₀ q hq⟩
  refine ⟨q₁, q₀, hq₀mem, hle₁, hle₀, hpos, ?_⟩
  rw [admixtureLRTStatistic, h₁, h₀, jointLogLikelihood_eq_log (hpos.trans_le (hle₁ q₀)),
    jointLogLikelihood_eq_log hpos]

/-- **The likelihood-ratio statistic is nonnegative.** If the rows of the `A × B` matrix `C` sum
to `1`, then `Λ ≥ 0` for every error probability and all population data.

Source: derived here. -/
theorem admixtureLRTStatistic_nonneg (ε : I) {C : Matrix (Fin A) (Fin B) ℝ}
    (hC : ∀ i, ∑ j, C i j = 1) (Danc : Fin B → SiteData) (Dmod : Fin A → SiteData) :
    0 ≤ admixtureLRTStatistic ε C Danc Dmod := by
  by_cases h : (∀ j, (Danc j).Feasible) ∧ ∀ i, (Dmod i).Feasible
  · obtain ⟨q₁, q₀, -, hle₁, -, hpos, hΛ⟩ := exists_admixtureLRTStatistic_eq ε hC h.1 h.2
    rw [hΛ, jointLogLikelihood_eq_log (hpos.trans_le (hle₁ q₀)), jointLogLikelihood_eq_log hpos]
    linarith [Real.log_le_log hpos (hle₁ q₀)]
  · have hzero : jointLikelihood ε Danc Dmod = fun _ => 0 := by
      funext q
      simp only [not_and_or, not_forall] at h
      rcases h with ⟨j, hj⟩ | ⟨i, hi⟩
      · rw [jointLikelihood,
          prod_eq_zero (mem_univ j) (siteLikelihood_eq_zero_of_not_feasible ε hj _), zero_mul]
      · rw [jointLikelihood,
          prod_eq_zero (mem_univ i) (siteLikelihood_eq_zero_of_not_feasible ε hi _), mul_zero]
    have hne : (admixtureNull C).Nonempty := ⟨_, half_mem_admixtureNull hC⟩
    rw [admixtureLRTStatistic, hzero, Set.range_const, hne.image_const]
    simp

/-! ### Genomic control -/

/-- **Genomic control matches the median of `χ²_A`.** For a finite set `S` of SNPs with
statistics `Λ s` and the genomic-control factor `λ = genomicControlFactor A S Λ`, if `λ ≠ 0`,
then the corrected statistics `Λ s / λ` of the SNPs of `S` have midpoint median `m_A`, the
`1/2`-quantile of `χ²_A`.

Source: derived here, for the genomic control of I. Mathieson, I. Lazaridis, N. Rohland et al.,
"Genome-wide patterns of selection in 230 ancient Eurasians", Nature 528 (2015), 499–503,
Methods, "Genome-wide scan for selection", which chooses `λ` so that the corrected statistics
match the median of the null `χ²` law. -/
theorem midpointMedian_div_genomicControlFactor (A : ℕ) {ι : Type*} (S : Finset ι) (Λ : ι → ℝ)
    (h : genomicControlFactor A S Λ ≠ 0) :
    (S.val.map fun s => Λ s / genomicControlFactor A S Λ).midpointMedian =
      cdfQuantile (chiSquareMeasure A) (1 / 2) := by
  have hc : genomicControlFactor A S Λ =
      (S.val.map Λ).midpointMedian / cdfQuantile (chiSquareMeasure A) (1 / 2) := rfl
  have hm : cdfQuantile (chiSquareMeasure A) (1 / 2) ≠ 0 := fun h0 => h (by rw [hc, h0, div_zero])
  have hmed : (S.val.map Λ).midpointMedian ≠ 0 := fun h0 => h (by rw [hc, h0, zero_div])
  have hmap : (S.val.map fun s => Λ s / genomicControlFactor A S Λ) =
      (S.val.map Λ).map ((genomicControlFactor A S Λ)⁻¹ * ·) := by
    rw [Multiset.map_map]
    congr 1
    funext s
    simp [div_eq_inv_mul]
  rw [hmap, Multiset.midpointMedian_map_mul, hc]
  field_simp

end Domains.Biology.StatisticalGenetics.AdmixtureSelectionScan
