/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquaresMinimizers
public import MathlibExt.Probability.Distributions.GaussianCdf
public import MathlibExt.Probability.Statistics.MultipleTesting.Sidak

/-!
# MAGENTA's best-SNP gene score, its confounder regression and Šidák's correction

MAGENTA scores each gene of a genome-wide association study by its most significant SNP. Gene `g`
is assigned the set `I(g)` of SNPs lying within its extended boundaries, a margin upstream of its
most extreme transcription start and a margin downstream of its most extreme transcription end
(`extendedGeneSNPs`; MAGENTA uses 110 kb and 40 kb), and its score is the smallest p-value of
those SNPs, `p_g^min = min_{i ∈ I(g)} p_i` (`bestSNPPValue`), turned into the z-score
`z_g = Φ⁻¹(1 - p_g^min)` (`bestSNPZScore`). The best-SNP score depends on gene properties such
as the size of the gene and its number of SNPs, so MAGENTA regresses the z-scores of all genes on
such properties, with no intercept, and uses the residuals as corrected z-scores
(`correctedZScore`), read back as corrected p-values through the upper tail of the standard
normal law (`correctedPValue`). The analytical alternatives it is compared with are Šidák's
correction `1 - (1 - p_g^min) ^ N_g` for the `N_g = |I(g)|` SNPs of the gene (`sidakPValue`)
and its variant `1 - (1 - p_g^min) ^ ((N_g + 1) / 2)` (`modifiedSidakPValue`).

## Main definitions

* `extendedGeneSNPs`: the SNPs of a gene's chromosome within its extended boundaries.
* `bestSNPPValue`, `bestSNPZScore`: the best-SNP p-value `p_g^min` and its z-score.
* `correctedZScore`, `correctedPValue`: the residual `ε_g` of the least-squares regression of the
  z-scores on the gene properties without intercept, and `1 - Φ(ε_g)`.
* `sidakPValue`, `modifiedSidakPValue`: the Šidák gene p-value and its `(N_g + 1) / 2` variant.

## Main results

* `bestSNPPValue_le_of_subset`: a gene whose SNP set contains another gene's has a best-SNP
  p-value at most the other's.
* `correctedZScore_eq_of_mem_rssMinimizers`: the corrected z-scores are `z_g - ∑_r β_r v_{gr}`
  for every least-squares coefficient vector `β`.
* `measure_bestSNPPValue_le`, `hasLaw_sidakPValue`: when the p-values of the SNPs of a gene are
  independent and each uniform on `[0, 1]`, `P(p_g^min ≤ x) = 1 - (1 - x) ^ N_g` for
  `x ∈ [0, 1]`, and the Šidák gene p-value is uniform on `[0, 1]`.
* `bestSNPPValue_le_modifiedSidakPValue`, `modifiedSidakPValue_le_sidakPValue`: for
  `p_g^min ∈ [0, 1]`, `p_g^min` is at most the modified Šidák gene p-value, which is at most the
  Šidák gene p-value.

The file also proves `one_sub_cdf_bestSNPZScore` (`1 - Φ(z_g) = p_g^min` for
`p_g^min ∈ (0, 1)`), `sum_mul_correctedZScore_eq_zero` (the corrected z-scores are orthogonal to
every gene property) and `sidakPValue_mem_Icc` (the Šidák gene p-value lies in `[0, 1]` when
`p_g^min` does).

## Implementation notes

* The z-score is the upper-tail standard normal quantile `Φ⁻¹(1 - p)`, so that smaller p-values
  give larger z-scores, and the corrected p-value is the upper tail `1 - Φ(ε_g)`; with no gene
  property the corrected p-value is `p_g^min` again for `p_g^min ∈ (0, 1)`
  (`one_sub_cdf_bestSNPZScore`). The source computes the z-score from the standard normal law
  with mean `0` and standard deviation `1` without naming the tail. In its Results (p. 4), larger
  genes receive more significant scores (Figure S2) and Table 1 reports positive correlations
  between the z-scores and gene size, which rules out the lower tail `Φ⁻¹(p)`; of the remaining
  readings, the one-sided upper tail is the one under which the corrected p-value is `p_g^min`
  again when no property is corrected for.
* The step-wise selection of the gene properties is not modeled. The columns of the matrix `V`
  are the properties of the final model, and the corrected z-scores are the least-squares
  residuals of that model. The source's final model keeps five of its six candidate properties
  (it sets the coefficient of the genetic distance to `0`).
* The source leaves genes without SNPs out of the analysis; the definitions ask `I(g)` to be
  nonempty.
* Positions are real numbers in any unit of length, with the margins in the same unit; the
  strand is a Boolean, `true` for a gene transcribed towards increasing positions.

## References

* [A. V. Segrè, DIAGRAM Consortium, MAGIC investigators, L. Groop, V. K. Mootha, M. J. Daly and
  D. Altshuler, *Common Inherited Variation in Mitochondrial Genes Is Not Enriched for
  Associations with Type 2 Diabetes or Related Glycemic Traits* (Results, p. 4, Table 1 and
  Figure S2; Materials and Methods, Steps 1–3, the comparison to analytical gene score correction
  methods, Eqs. (1)–(5), and the subsection on identifying confounders on gene association
  scores)][segre2010mitochondrial].
* [S. F. Saccone et al., *Cholinergic nicotinic receptor genes implicated in a nicotine
  dependence association study targeting 348 candidate genes with 3713 SNPs* (Hum. Mol. Genet. 16
  (2007), no. 1, 36–49)][saccone2007cholinergic] (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.BestSNPGeneScore

open MeasureTheory ProbabilityTheory Matrix
open Cslib.MachineLearning.LeastSquares MathlibExt.Probability.Statistics.MultipleTesting

variable {S G C R : Type*}

open scoped Classical in
/-- **SNPs in the extended boundaries of a gene.** Let $\mathcal S$ be a finite set of SNPs, SNP
$i$ lying on chromosome $\kappa_i$ at the real position $x_i$, and let gene $g$ lie on chromosome
$c_g$, with its most extreme transcription start at position $a_g$ and its most extreme
transcription end at position $b_g$, transcribed towards increasing positions when its strand
flag $\sigma_g$ is true and towards decreasing positions when it is false. For real margins $u$
and $d$, the SNPs assigned to $g$ are those of its chromosome lying from $u$ upstream of the
transcription start to $d$ downstream of the transcription end:
$$I(g) = \{ i \in \mathcal S : \kappa_i = c_g,\ a_g - u \le x_i \le b_g + d \}$$
when $\sigma_g$ is true, and
$$I(g) = \{ i \in \mathcal S : \kappa_i = c_g,\ b_g - d \le x_i \le a_g + u \}$$
when $\sigma_g$ is false.

Source: [A. V. Segrè et al., *Common Inherited Variation in Mitochondrial Genes Is Not Enriched
for Associations with Type 2 Diabetes or Related Glycemic Traits* (Materials and Methods,
Step 1, p. 11)][segre2010mitochondrial], which takes $u = 110$ kb and $d = 40$ kb for its
analyses of type 2 diabetes, glycemic traits and lipid traits. -/
noncomputable def extendedGeneSNPs (snps : Finset S) (snpChrom : S → C) (snpPos : S → ℝ)
    (geneChrom : G → C) (forward : G → Bool) (txStart txEnd : G → ℝ) (up down : ℝ) (g : G) :
    Finset S :=
  snps.filter fun i => snpChrom i = geneChrom g ∧
    if forward g then txStart g - up ≤ snpPos i ∧ snpPos i ≤ txEnd g + down
    else txEnd g - down ≤ snpPos i ∧ snpPos i ≤ txStart g + up

/-- **Best-SNP p-value of a gene.** Let gene $g$ be assigned a nonempty finite set $I(g)$ of SNPs,
and let $p_i$ be the real association p-value of SNP $i$. The best-SNP p-value of $g$ is the
smallest p-value of its SNPs,
$$p_g^{\min} = \min_{i \in I(g)} p_i.$$

Source: [A. V. Segrè et al., *Common Inherited Variation in Mitochondrial Genes Is Not Enriched
for Associations with Type 2 Diabetes or Related Glycemic Traits* (Materials and Methods,
Step 2, Eq. (1), p. 11)][segre2010mitochondrial]. -/
noncomputable def bestSNPPValue (I : G → Finset S) (p : S → ℝ) (g : G) (hg : (I g).Nonempty) :
    ℝ :=
  (I g).inf' hg p

/-- **Best-SNP z-score of a gene.** Let gene $g$ be assigned a nonempty finite set $I(g)$ of SNPs
with real association p-values $p_i$, and let $p_g^{\min} = \min_{i \in I(g)} p_i$. The
best-SNP z-score of $g$ is
$$z_g = \Phi^{-1}(1 - p_g^{\min}),$$
where $\Phi^{-1}$ is the standard normal quantile function:
$\Phi^{-1}(u) = \inf \lbrace x \in \mathbb R : u \le \Phi(x) \rbrace$ for $0 < u < 1$, with
$\Phi$ the distribution function of the standard normal law, and $\Phi^{-1}(u) = 0$ for every
other real $u$, so that $z_g = 0$ when $p_g^{\min} \le 0$ or $p_g^{\min} \ge 1$.

Source: introduced here, for the z-score of the best-SNP p-value of [A. V. Segrè et al., *Common
Inherited Variation in Mitochondrial Genes Is Not Enriched for Associations with Type 2 Diabetes
or Related Glycemic Traits* (Materials and Methods, Step 2, p. 11)][segre2010mitochondrial], which
is computed there from the normal law with mean $0$ and standard deviation $1$. -/
noncomputable def bestSNPZScore (I : G → Finset S) (p : S → ℝ) (g : G) (hg : (I g).Nonempty) :
    ℝ :=
  cdfQuantile (gaussianReal 0 1) (1 - bestSNPPValue I p g hg)

variable [Fintype R] {m : ℕ}

/-- **Confounder-corrected gene z-scores.** Let genes $g = 0, \dots, m - 1$ each be assigned a
nonempty finite set $I(g)$ of SNPs with real association p-values $p_i$, and let
$z_g = \Phi^{-1}(1 - \min_{i \in I(g)} p_i)$ be the best-SNP z-score of gene $g$, where
$\Phi^{-1}$ is the standard normal quantile function:
$\Phi^{-1}(u) = \inf \lbrace x \in \mathbb R : u \le \Phi(x) \rbrace$ for $0 < u < 1$, with
$\Phi$ the distribution function of the standard normal law, and $\Phi^{-1}(u) = 0$ for every
other real $u$. Let $R$ be a finite set of gene properties, gene $g$ having the real value
$v_{gr}$ of property $r$. The corrected z-score of gene $g$ is the residual
$$\varepsilon_g = z_g - \sum_{r \in R} \hat\beta_r v_{gr}$$
of the least-squares regression of the z-scores on the properties with no intercept, where
$\hat\beta \in \mathbb R^R$ is a minimizer, fixed once and for all, of the residual sum of squares
$$\beta \mapsto \sum_{g = 0}^{m - 1} \Bigl(z_g - \sum_{r \in R} \beta_r v_{gr}\Bigr)^2.$$

Source: introduced here, for the corrected gene z-score of [A. V. Segrè et al., *Common Inherited
Variation in Mitochondrial Genes Is Not Enriched for Associations with Type 2 Diabetes or Related
Glycemic Traits* (Materials and Methods, Step 3, Eqs. (2) and (3), p. 11, and the subsection on
identifying confounders on gene association scores, p. 12)][segre2010mitochondrial], which is
defined there by a regression fitted over all genes by step-wise multiple linear regression, a
property entering at $p < 0.05$ and leaving at $p > 0.1$, on five gene properties: gene size and
the numbers of SNPs, of independent SNPs, of recombination hotspots and of linkage disequilibrium
units per kilobase. -/
noncomputable def correctedZScore (I : Fin m → Finset S) (hI : ∀ g, (I g).Nonempty) (p : S → ℝ)
    (V : Matrix (Fin m) R ℝ) (g : Fin m) : ℝ :=
  let z : Fin m → ℝ := fun g => bestSNPZScore I p g (hI g)
  z g - (V *ᵥ (exists_rss_le V z).choose) g

/-- **Corrected gene p-value.** Let genes $g = 0, \dots, m - 1$ each be assigned a nonempty finite
set $I(g)$ of SNPs with real association p-values $p_i$, and let
$z_g = \Phi^{-1}(1 - \min_{i \in I(g)} p_i)$ be the best-SNP z-score of gene $g$, where $\Phi$ is
the distribution function of the standard normal law and $\Phi^{-1}$ its quantile function:
$\Phi^{-1}(u) = \inf \lbrace x \in \mathbb R : u \le \Phi(x) \rbrace$ for $0 < u < 1$, and
$\Phi^{-1}(u) = 0$ for every other real $u$. Let $R$ be a finite set of gene properties, gene $g$
having the real value $v_{gr}$ of property $r$, and let
$\varepsilon_g = z_g - \sum_{r \in R} \hat\beta_r v_{gr}$ be the corrected z-score, the residual
of the least-squares regression of the z-scores on the properties with no intercept, where
$\hat\beta \in \mathbb R^R$ is a minimizer, fixed once and for all, of the residual sum of squares
$$\beta \mapsto \sum_{g = 0}^{m - 1} \Bigl(z_g - \sum_{r \in R} \beta_r v_{gr}\Bigr)^2.$$
The corrected gene p-value of gene $g$ is
$$p'_g = 1 - \Phi(\varepsilon_g).$$

Source: introduced here, for the corrected gene p-value of [A. V. Segrè et al., *Common Inherited
Variation in Mitochondrial Genes Is Not Enriched for Associations with Type 2 Diabetes or Related
Glycemic Traits* (Materials and Methods, Step 3, p. 11)][segre2010mitochondrial], which is
computed there from the corrected z-score with the normal law of mean $0$ and standard deviation
$1$. -/
noncomputable def correctedPValue (I : Fin m → Finset S) (hI : ∀ g, (I g).Nonempty) (p : S → ℝ)
    (V : Matrix (Fin m) R ℝ) (g : Fin m) : ℝ :=
  1 - cdf (gaussianReal 0 1) (correctedZScore I hI p V g)

/-- **Šidák gene p-value.** Let gene $g$ be assigned a nonempty finite set $I(g)$ of $N_g$ SNPs
with real association p-values $p_i$, and let $p_g^{\min} = \min_{i \in I(g)} p_i$. The Šidák
gene p-value of $g$ is
$$p_g^{\mathrm{Sidak}} = 1 - (1 - p_g^{\min})^{N_g}.$$

Source: [A. V. Segrè et al., *Common Inherited Variation in Mitochondrial Genes Is Not Enriched
for Associations with Type 2 Diabetes or Related Glycemic Traits* (Materials and Methods,
comparison to analytical gene score correction methods, Eq. (4), p. 11)][segre2010mitochondrial],
where $N_g$ is the number of SNPs of the gene with association statistics. -/
noncomputable def sidakPValue (I : G → Finset S) (p : S → ℝ) (g : G) (hg : (I g).Nonempty) : ℝ :=
  sidakCorrection (I g).card (bestSNPPValue I p g hg)

/-- **Modified Šidák gene p-value.** Let gene $g$ be assigned a nonempty finite set $I(g)$ of $N_g$
SNPs with real association p-values $p_i$, and let $p_g^{\min} = \min_{i \in I(g)} p_i$. The
modified Šidák gene p-value of $g$ is
$$1 - (1 - p_g^{\min})^{(N_g + 1)/2},$$
with the real power $b^y$, which is $e^{y \log b}$ for $b > 0$, $0$ for $b = 0$ (here $y > 0$)
and $|b|^y \cos(\pi y)$ for $b < 0$, that is, for $p_g^{\min} > 1$.

Source: [A. V. Segrè et al., *Common Inherited Variation in Mitochondrial Genes Is Not Enriched
for Associations with Type 2 Diabetes or Related Glycemic Traits* (Materials and Methods,
comparison to analytical gene score correction methods, Eq. (5),
p. 12)][segre2010mitochondrial], where this modification of Šidák's correction adjusts for
linkage disequilibrium, taking about half of the SNPs of a region to be in tight linkage
disequilibrium. The modification was proposed by [S. F. Saccone et al., *Cholinergic nicotinic
receptor genes implicated in a nicotine dependence association study targeting 348 candidate
genes with 3713 SNPs* (Hum. Mol. Genet. 16 (2007), no. 1, 36–49)][saccone2007cholinergic]
(not read; unverified). -/
noncomputable def modifiedSidakPValue (I : G → Finset S) (p : S → ℝ) (g : G)
    (hg : (I g).Nonempty) : ℝ :=
  1 - (1 - bestSNPPValue I p g hg) ^ (((I g).card + 1 : ℝ) / 2)

/-! ### The best-SNP score -/

/-- **Adding SNPs does not raise the best-SNP p-value.** Let $I$ and $J$ assign finite sets of
SNPs to genes, let $p_i$ be real SNP p-values, and let $g$ and $g'$ be genes with $I(g)$ nonempty
and $I(g) \subseteq J(g')$. Then
$$\min_{i \in J(g')} p_i \le \min_{i \in I(g)} p_i.$$

Source: derived here. -/
theorem bestSNPPValue_le_of_subset {I J : G → Finset S} (p : S → ℝ) {g g' : G}
    (hg : (I g).Nonempty) (h : I g ⊆ J g') :
    bestSNPPValue J p g' (hg.mono h) ≤ bestSNPPValue I p g hg :=
  Finset.inf'_mono p h hg

theorem one_sub_cdf_bestSNPZScore (I : G → Finset S) (p : S → ℝ) (g : G) (hg : (I g).Nonempty)
    (hp : bestSNPPValue I p g hg ∈ Set.Ioo (0 : ℝ) 1) :
    1 - cdf (gaussianReal 0 1) (bestSNPZScore I p g hg) = bestSNPPValue I p g hg := by
  rw [bestSNPZScore, cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero)
    ⟨by linarith [hp.2], by linarith [hp.1]⟩, sub_sub_cancel]

/-! ### The confounder regression -/

/-- **The corrected z-scores are the residuals of every least-squares fit.** Let genes
$g = 0, \dots, m - 1$ each be assigned a nonempty finite set $I(g)$ of SNPs with real association
p-values $p_i$, let $z_g = \Phi^{-1}(1 - \min_{i \in I(g)} p_i)$ be the best-SNP z-score of gene
$g$, where $\Phi$ is the distribution function of the standard normal law and $\Phi^{-1}$ its
quantile function ($\Phi^{-1}(u) = \inf \lbrace x : u \le \Phi(x) \rbrace$ for $0 < u < 1$ and
$\Phi^{-1}(u) = 0$ otherwise), and let $v_{gr}$ be the real value of property $r$ of gene $g$,
for $r$ in a finite set $R$. Let $\beta \in \mathbb R^R$ minimize the residual sum of squares
$$\beta' \mapsto \sum_{g = 0}^{m - 1} \Bigl(z_g - \sum_{r \in R} \beta'_r v_{gr}\Bigr)^2.$$
Then the corrected z-score of every gene $g$, the residual of the regression of the z-scores on
the properties with no intercept at a fixed minimizer, is
$$\varepsilon_g = z_g - \sum_{r \in R} \beta_r v_{gr}.$$

Source: derived here. -/
theorem correctedZScore_eq_of_mem_rssMinimizers (I : Fin m → Finset S)
    (hI : ∀ g, (I g).Nonempty) (p : S → ℝ) (V : Matrix (Fin m) R ℝ) {β : R → ℝ}
    (hβ : β ∈ rssMinimizers V (fun g => bestSNPZScore I p g (hI g))) (g : Fin m) :
    correctedZScore I hI p V g = bestSNPZScore I p g (hI g) - (V *ᵥ β) g := by
  set z : Fin m → ℝ := fun g => bestSNPZScore I p g (hI g)
  have hnormal := (rss_le_iff_normal V z _).1 (exists_rss_le V z).choose_spec
  have hfit := (mem_rssMinimizers_iff_fit_eq hnormal β).1 hβ
  simp only [correctedZScore, hfit]

theorem sum_mul_correctedZScore_eq_zero (I : Fin m → Finset S) (hI : ∀ g, (I g).Nonempty)
    (p : S → ℝ) (V : Matrix (Fin m) R ℝ) (r : R) :
    ∑ g, V g r * correctedZScore I hI p V g = 0 := by
  set z : Fin m → ℝ := fun g => bestSNPZScore I p g (hI g)
  have hnormal := (normal_iff V z _).1
    ((rss_le_iff_normal V z _).1 (exists_rss_le V z).choose_spec)
  have h := congrFun hnormal r
  simp only [mulVec, dotProduct, transpose_apply, Pi.sub_apply, Pi.zero_apply] at h
  simpa only [correctedZScore, mulVec, dotProduct] using h

/-! ### Šidák's correction -/

/-- **Null law of the best-SNP p-value.** Let $\mu$ be a measure on a measurable space $\Omega$, let
gene $g$ be assigned a nonempty finite set $I(g)$ of $N_g$ SNPs, and let the p-values $p_i$ of the
SNPs be real random variables on $\Omega$ such that those of the SNPs of $I(g)$ are independent
under $\mu$, each with the uniform law on $[0, 1]$ under $\mu$. Then for every $x \in [0, 1]$,
$$\mu\{\omega : p_g^{\min}(\omega) \le x\} = 1 - (1 - x)^{N_g},$$
where $p_g^{\min}(\omega) = \min_{i \in I(g)} p_i(\omega)$.

Source: derived here. -/
theorem measure_bestSNPPValue_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : G → Finset S) {p : S → Ω → ℝ} (g : G) (hg : (I g).Nonempty)
    (hind : iIndepFun (fun i : I g => p i) μ)
    (hunif : ∀ i ∈ I g, HasLaw (p i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    μ {ω | bestSNPPValue I (fun i => p i ω) g hg ≤ x} =
      ENNReal.ofReal (1 - (1 - x) ^ (I g).card) :=
  measure_inf'_le_eq_of_iIndepFun hg hind hunif hx

/-- **The Šidák gene p-value is uniform under independence.** Let $\mu$ be a measure on a
measurable space $\Omega$, let gene $g$ be assigned a nonempty finite set $I(g)$ of $N_g$ SNPs, and
let the p-values $p_i$ of the SNPs be real random variables on $\Omega$ such that those of the
SNPs of $I(g)$ are independent under $\mu$, each with the uniform law on $[0, 1]$ under $\mu$.
Then the Šidák gene p-value
$$p_g^{\mathrm{Sidak}} = 1 - \bigl(1 - \min_{i \in I(g)} p_i\bigr)^{N_g}$$
has the uniform law on $[0, 1]$ under $\mu$.

Source: derived here. -/
theorem hasLaw_sidakPValue {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : G → Finset S) {p : S → Ω → ℝ} (g : G) (hg : (I g).Nonempty)
    (hind : iIndepFun (fun i : I g => p i) μ)
    (hunif : ∀ i ∈ I g, HasLaw (p i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    HasLaw (fun ω => sidakPValue I (fun i => p i ω) g hg)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) μ :=
  hasLaw_sidakCorrection_inf'_of_iIndepFun hg hind hunif

theorem sidakPValue_mem_Icc (I : G → Finset S) (p : S → ℝ) (g : G) (hg : (I g).Nonempty)
    (hp : bestSNPPValue I p g hg ∈ Set.Icc (0 : ℝ) 1) :
    sidakPValue I p g hg ∈ Set.Icc (0 : ℝ) 1 :=
  sidakCorrection_mem_Icc _ hp

/-- **The modified Šidák gene p-value is at least the best-SNP p-value.** Let gene $g$ be assigned
a nonempty finite set $I(g)$ of $N_g$ SNPs with real association p-values $p_i$, and let
$p_g^{\min} = \min_{i \in I(g)} p_i$ lie in $[0, 1]$. Then
$$p_g^{\min} \le 1 - (1 - p_g^{\min})^{(N_g + 1)/2}.$$

Source: derived here. -/
theorem bestSNPPValue_le_modifiedSidakPValue (I : G → Finset S) (p : S → ℝ) (g : G)
    (hg : (I g).Nonempty) (hp : bestSNPPValue I p g hg ∈ Set.Icc (0 : ℝ) 1) :
    bestSNPPValue I p g hg ≤ modifiedSidakPValue I p g hg := by
  have hN : (1 : ℝ) ≤ (I g).card := by exact_mod_cast hg.card_pos
  have h := Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.2 hp.2) (by linarith [hp.1])
    zero_le_one (show (1 : ℝ) ≤ ((I g).card + 1 : ℝ) / 2 by linarith)
  rw [Real.rpow_one] at h
  rw [modifiedSidakPValue]
  linarith

/-- **The modified Šidák gene p-value is at most the Šidák gene p-value.** Let gene $g$ be
assigned a nonempty finite set $I(g)$ of $N_g$ SNPs with real association p-values $p_i$, and let
$p_g^{\min} = \min_{i \in I(g)} p_i$ lie in $[0, 1]$. Then
$$1 - (1 - p_g^{\min})^{(N_g + 1)/2} \le 1 - (1 - p_g^{\min})^{N_g}.$$

Source: derived here. -/
theorem modifiedSidakPValue_le_sidakPValue (I : G → Finset S) (p : S → ℝ) (g : G)
    (hg : (I g).Nonempty) (hp : bestSNPPValue I p g hg ∈ Set.Icc (0 : ℝ) 1) :
    modifiedSidakPValue I p g hg ≤ sidakPValue I p g hg := by
  have hN : (1 : ℝ) ≤ (I g).card := by exact_mod_cast hg.card_pos
  have h := Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.2 hp.2) (by linarith [hp.1])
    (by positivity) (show ((I g).card + 1 : ℝ) / 2 ≤ (I g).card by linarith)
  rw [Real.rpow_natCast] at h
  rw [modifiedSidakPValue, sidakPValue, sidakCorrection]
  linarith

end Domains.Biology.StatisticalGenetics.BestSNPGeneScore
