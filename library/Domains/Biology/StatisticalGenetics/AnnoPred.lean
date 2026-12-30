/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.StratifiedLDScore
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Annotation-informed spike-and-slab priors

AnnoPred builds two spike-and-slab priors for the effect sizes $\beta_i$ of $M$ SNPs from
annotation categories $S_j$ with coefficient estimates $\hat\tau_j$ of stratified LD-score
regression.

1. For a positive total $\sum_k \sum_{j : k \in S_j} \hat\tau_j$ of the per-SNP estimates, an
   overall causal proportion $p_0 \in (0, 1]$ and a heritability estimate $\hat H^2 > 0$, put
   $c = \hat H^2 / \sum_k \sum_{j : k \in S_j} \hat\tau_j$ and
   $\hat\sigma_i^2 = c \sum_{j : i \in S_j} \hat\tau_j$, and suppose $\hat\sigma_i^2 \ge 0$ for
   every SNP. The first prior is $p_0 \mathcal N(0, \hat\sigma_i^2 / p_0) + (1 - p_0) \delta_0$; its
   variance is $\hat\sigma_i^2$, the variances add up to $\hat H^2$, and it is the point-normal
   prior of LDpred when only a whole-genome category carries a nonzero estimate.
2. For a nonzero total, $p_0 \in (0, 1]$, a real $\hat H^2$ and a total heritability $H_0^2 > 0$,
   let $T_i$ be the class of SNPs with the same annotation membership as SNP $i$, $M_{T_i}$ its
   size, $\hat H^2_{T_i}$ the share of $\hat H^2$ apportioned to it in proportion to the per-SNP
   estimates, $V = H_0^2 / (p_0 M)$ and $p_{T_i} = p_0 M \hat H^2_{T_i} / (M_{T_i} H_0^2)$, and
   suppose $0 \le p_{T_i} \le 1$ for every SNP. The second prior is
   $p_{T_i} \mathcal N(0, V) + (1 - p_{T_i}) \delta_0$; the expected heritability of a class is
   $p_{T_i} M_{T_i} V = \hat H^2_{T_i}$, and it is a single point-normal prior when only a
   whole-genome category carries a nonzero estimate.

## Conventions

* The per-SNP estimate of SNP $k$ is $\sum_C \hat\tau_C a_{kC}$ for the binary annotation matrix
  $a_{kj}$, which is $1$ if $k \in S_j$ and $0$ otherwise.
* The class $T_i$ is the set of SNPs whose row of the binary annotation matrix equals that of
  SNP $i$.

## Main declarations

* `annotationScaledPrior`, `annotationScaledPrior_spec`: the first prior and its properties.
* `annotationClassPrior`, `annotationClassPrior_spec`: the second prior and its properties.
-/

-- The per-SNP estimate is the per-SNP variance of the annotation model of stratified LD-score
-- regression (`StratifiedLDScore.Model.integral_chiSq_of_annot`) for the binary annotation
-- matrix; the size and the summed per-SNP estimates of a class are `StratifiedLDScore.catSize`
-- and `StratifiedLDScore.catH2` for the labeling of the SNPs by their annotation rows.

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Biology.StatisticalGenetics.AnnoPred

open StratifiedLDScore

-- The mixture `p N(0, v) + (1 - p) δ₀` of a centred Gaussian law and the point mass at `0`.
private noncomputable def spikeSlab (p : ℝ) (v : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal p • gaussianReal 0 v + ENNReal.ofReal (1 - p) • Measure.dirac 0

private theorem isProbabilityMeasure_spikeSlab {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : ℝ≥0) :
    IsProbabilityMeasure (spikeSlab p v) := by
  constructor
  simp only [spikeSlab, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)]
  simp

private theorem integral_id_spikeSlab (p : ℝ) (v : ℝ≥0) : ∫ x, x ∂spikeSlab p v = 0 := by
  have hG : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal (μ := 0) (v := v) 1)
  have hD : Integrable (fun x : ℝ => x) (Measure.dirac (0 : ℝ)) :=
    memLp_one_iff_integrable.1 (memLp_dirac (by simp))
  rw [spikeSlab, integral_add_measure (hG.smul_measure ENNReal.ofReal_ne_top)
      (hD.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_id_gaussianReal, integral_dirac]
  simp

private theorem variance_id_spikeSlab {p : ℝ} (hp0 : 0 ≤ p) (v : ℝ≥0) :
    Var[id; spikeSlab p v] = p * v := by
  rw [variance_of_integral_eq_zero aemeasurable_id (integral_id_spikeSlab p v)]
  have hG : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hD : Integrable (fun x : ℝ => x ^ 2) (Measure.dirac (0 : ℝ)) :=
    memLp_one_iff_integrable.1 (memLp_dirac (by simp))
  -- The second moment of a centred Gaussian law is its variance.
  have hGv : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
    have h := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 v) aemeasurable_id
      integral_id_gaussianReal
    rw [variance_id_gaussianReal] at h
    simpa using h.symm
  simp only [id, spikeSlab]
  rw [integral_add_measure (hG.smul_measure ENNReal.ofReal_ne_top)
      (hD.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, hGv, integral_dirac]
  simp [ENNReal.toReal_ofReal hp0]

-- The second moment of the mixture `p N(0, v) + (1 - p) δ₀`, for `0 ≤ p`.
private theorem integral_sq_spikeSlab {p : ℝ} (hp0 : 0 ≤ p) (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂spikeSlab p v = p * v := by
  rw [← variance_id_spikeSlab hp0 v,
    variance_of_integral_eq_zero aemeasurable_id (integral_id_spikeSlab p v)]
  rfl

variable {M : ℕ} {ι : Type*} [Fintype ι]

/-- **Annotation-scaled spike-and-slab prior.** Let $M$ SNPs, numbered $0, \ldots, M - 1$, carry
annotation categories $S_j \subseteq \{0, \ldots, M - 1\}$, indexed by $j$ in a finite set, with
real coefficient estimates $\hat\tau_j$, and suppose that the total
$\sum_k \sum_{j : k \in S_j} \hat\tau_j$ of the per-SNP estimates $\sum_{j : k \in S_j} \hat\tau_j$
is positive. Let $p_0 \in (0, 1]$ be the overall proportion of causal SNPs and $\hat H^2 > 0$ an
estimate of the heritability. Put $c = \hat H^2 / \sum_k \sum_{j : k \in S_j} \hat\tau_j$, which is
positive, and $\hat\sigma_i^2 = c \sum_{j : i \in S_j} \hat\tau_j$, so that
$\sum_i \hat\sigma_i^2 = \hat H^2$, and suppose that $\hat\sigma_i^2 \ge 0$ for every SNP $i$. The
prior of the effect size $\beta_i$ of SNP $i$ is the probability measure on the real line

$$\beta_i \sim p_0 \, \mathcal N\Big(0, \frac{\hat\sigma_i^2}{p_0}\Big) + (1 - p_0) \, \delta_0.$$

It is the mixture, with weights $p_0$ and $1 - p_0$, of the normal law with mean $0$ and variance
$\hat\sigma_i^2 / p_0$ (the point mass at $0$ when $\hat\sigma_i^2 = 0$) and the point mass
$\delta_0$ at $0$. The page's setting has the whole genome as a category $S_0$; the definition
takes any finite family of categories.

Source: as defined on the repository page [Annotation-informed spike-and-slab priors for
polygenic risk prediction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/annotation-informed-polygenic-risk-prediction/annopred-annotation-informed-spike-and-slab-priors.md),
which gives no full reference and credits Hu Y, Lu Q, Powles R, Yao X, Yang C, Fang F, Xu X,
Zhao H, *Leveraging functional annotations in genetic risk prediction for human complex diseases*
(2017) (Methods, *Heritability partition* and *Empirical prior of effect size*) (not read;
unverified). -/
noncomputable def annotationScaledPrior (S : ι → Finset (Fin M))
    (τ : {τ : ι → ℝ // 0 < ∑ k, ∑ j with k ∈ S j, τ j}) (p₀ : Set.Ioc (0 : ℝ) 1)
    (H2 : Set.Ioi (0 : ℝ))
    (hσ : ∀ i, 0 ≤ (H2 : ℝ) / (∑ k, ∑ j with k ∈ S j, τ.1 j) * ∑ j with i ∈ S j, τ.1 j)
    (i : Fin M) : ProbabilityMeasure ℝ :=
  ⟨spikeSlab p₀ ⟨(H2 : ℝ) / (∑ k, ∑ j with k ∈ S j, τ.1 j) * (∑ j with i ∈ S j, τ.1 j) / p₀,
      div_nonneg (hσ i) p₀.2.1.le⟩,
    isProbabilityMeasure_spikeSlab p₀.2.1.le p₀.2.2 _⟩

/-- **Annotation-scaled prior, unfolded.** Let $M$ SNPs, numbered $0, \ldots, M - 1$, carry
annotation categories $S_j \subseteq \{0, \ldots, M - 1\}$, indexed by $j$ in a finite set, with
real coefficient estimates $\hat\tau_j$ whose total $\sum_k \sum_{j : k \in S_j} \hat\tau_j$ is
positive. Let $p_0 \in (0, 1]$, $\hat H^2 > 0$,
$c = \hat H^2 / \sum_k \sum_{j : k \in S_j} \hat\tau_j$ and
$\hat\sigma_i^2 = c \sum_{j : i \in S_j} \hat\tau_j$, and suppose that $\hat\sigma_i^2 \ge 0$ for
every SNP $i$. For the annotation-scaled prior $p_0 \, \mathcal N(0, \hat\sigma_i^2 / p_0) +
(1 - p_0) \, \delta_0$ of the effect size $\beta_i$:
1. the constant $c$ is positive;
2. the prior is the mixture, with weights $p_0$ and $1 - p_0$, of the normal law with mean $0$
   and variance $\hat\sigma_i^2 / p_0$ and the point mass at $0$;
3. the prior variance of $\beta_i$ is $\hat\sigma_i^2$;
4. the total prior variance $\sum_i \hat\sigma_i^2$ is $\hat H^2$;
5. if one category $S_{j_0}$ is the whole genome $\{0, \ldots, M - 1\}$ and $\hat\tau_j = 0$ for
   every other category $S_j$, then every SNP has the point-normal prior of LDpred with causal
   proportion $p_0$ and heritability $\hat H^2$:
   $\beta_i \sim p_0 \, \mathcal N(0, \hat H^2 / (M p_0)) + (1 - p_0) \, \delta_0$.

Source: Derived here from the repository page [Annotation-informed spike-and-slab priors for
polygenic risk prediction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/annotation-informed-polygenic-risk-prediction/annopred-annotation-informed-spike-and-slab-priors.md),
which gives no full reference and credits Hu Y, Lu Q, Powles R, Yao X, Yang C, Fang F, Xu X,
Zhao H, *Leveraging functional annotations in genetic risk prediction for human complex diseases*
(2017) (Methods, *Heritability partition* and *Empirical prior of effect size*) (not read;
unverified). -/
theorem annotationScaledPrior_spec (S : ι → Finset (Fin M))
    (τ : {τ : ι → ℝ // 0 < ∑ k, ∑ j with k ∈ S j, τ j}) (p₀ : Set.Ioc (0 : ℝ) 1)
    (H2 : Set.Ioi (0 : ℝ))
    (hσ : ∀ i, 0 ≤ (H2 : ℝ) / (∑ k, ∑ j with k ∈ S j, τ.1 j) * ∑ j with i ∈ S j, τ.1 j) :
    0 < (H2 : ℝ) / (∑ k, ∑ j with k ∈ S j, τ.1 j) ∧
    (∀ i, (annotationScaledPrior S τ p₀ H2 hσ i : Measure ℝ) =
      ENNReal.ofReal p₀ • gaussianReal 0
          ((H2 : ℝ) / (∑ k, ∑ j with k ∈ S j, τ.1 j) * (∑ j with i ∈ S j, τ.1 j) / p₀).toNNReal +
        ENNReal.ofReal (1 - p₀) • Measure.dirac 0) ∧
    (∀ i, Var[id; (annotationScaledPrior S τ p₀ H2 hσ i : Measure ℝ)] =
      (H2 : ℝ) / (∑ k, ∑ j with k ∈ S j, τ.1 j) * ∑ j with i ∈ S j, τ.1 j) ∧
    ∑ i, Var[id; (annotationScaledPrior S τ p₀ H2 hσ i : Measure ℝ)] = H2 ∧
    ∀ j₀, S j₀ = Finset.univ → (∀ j, j ≠ j₀ → τ.1 j = 0) → ∀ i,
      (annotationScaledPrior S τ p₀ H2 hσ i : Measure ℝ) =
        ENNReal.ofReal p₀ • gaussianReal 0 ((H2 : ℝ) / (M * p₀)).toNNReal +
          ENNReal.ofReal (1 - p₀) • Measure.dirac 0 := by
  have hp₀ : (0 : ℝ) < p₀ := p₀.2.1
  have hH2 : (0 : ℝ) < H2 := H2.2
  have hunf (i : Fin M) : (annotationScaledPrior S τ p₀ H2 hσ i : Measure ℝ) =
      ENNReal.ofReal p₀ • gaussianReal 0
          ((H2 : ℝ) / (∑ k, ∑ j with k ∈ S j, τ.1 j) * (∑ j with i ∈ S j, τ.1 j) / p₀).toNNReal +
        ENNReal.ofReal (1 - p₀) • Measure.dirac 0 := by
    rw [Real.toNNReal_of_nonneg (div_nonneg (hσ i) hp₀.le)]
    rfl
  have hvar (i : Fin M) : Var[id; (annotationScaledPrior S τ p₀ H2 hσ i : Measure ℝ)] =
      (H2 : ℝ) / (∑ k, ∑ j with k ∈ S j, τ.1 j) * ∑ j with i ∈ S j, τ.1 j := by
    rw [hunf]
    refine (variance_id_spikeSlab hp₀.le _).trans ?_
    rw [Real.coe_toNNReal _ (div_nonneg (hσ i) hp₀.le)]
    field_simp
  refine ⟨div_pos hH2 τ.2, hunf, hvar, ?_, fun j₀ hS0 hτ0 i => ?_⟩
  · simp_rw [hvar, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ τ.2.ne'
  · have hs (k : Fin M) : ∑ j with k ∈ S j, τ.1 j = τ.1 j₀ := by
      rw [Finset.sum_eq_single_of_mem j₀ (by simp [hS0])]
      intro j _ hj
      exact hτ0 j hj
    have htot : (0 : ℝ) < M * τ.1 j₀ := by
      simpa [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using τ.2
    have hτj₀ : τ.1 j₀ ≠ 0 := by
      rintro h
      simp [h] at htot
    have hM : (M : ℝ) ≠ 0 := by
      rintro h
      simp [h] at htot
    rw [hunf]
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 4
    field_simp

/-- **Annotation-class spike-and-slab prior.** Let $M$ SNPs, numbered $0, \ldots, M - 1$, carry
annotation categories $S_j \subseteq \{0, \ldots, M - 1\}$, indexed by $j$ in a finite set, with
real coefficient estimates $\hat\tau_j$, and suppose that the total
$\sum_k \sum_{j : k \in S_j} \hat\tau_j$ of the per-SNP estimates $\sum_{j : k \in S_j} \hat\tau_j$
is not zero. Let $p_0 \in (0, 1]$ be the overall proportion of causal SNPs, $\hat H^2$ a real
estimate of the heritability and $H_0^2 > 0$ the total heritability. Let $T_i$ be the set of SNPs
with exactly the same annotation membership as SNP $i$, that is, the SNPs $k$ with $k \in S_j$
exactly when $i \in S_j$, for every category $S_j$, and $M_{T_i}$ its number of SNPs. Apportion
$\hat H^2$ to $T_i$ in proportion to the per-SNP estimates,

$$\hat H_{T_i}^2 = \frac{\sum_{k \in T_i} \sum_{j : k \in S_j} \hat\tau_j}
{\sum_k \sum_{j : k \in S_j} \hat\tau_j} \, \hat H^2.$$

Put $V = H_0^2 / (p_0 M)$, so that $H_0^2 = p_0 M V$, and
$p_{T_i} = p_0 M \hat H_{T_i}^2 / (M_{T_i} H_0^2)$. Suppose that $0 \le p_{T_i} \le 1$ for every
SNP $i$. The prior of the effect size $\beta_i$ of SNP $i$ is the probability measure on the real
line

$$\beta_i \sim p_{T_i} \, \mathcal N(0, V) + (1 - p_{T_i}) \, \delta_0.$$

It is the mixture, with weights $p_{T_i}$ and $1 - p_{T_i}$, of the normal law with mean $0$ and
variance $V$ and the point mass $\delta_0$ at $0$. The page's setting has the whole genome as a
category $S_0$; the definition takes any finite family of categories.

Source: as defined on the repository page [Annotation-informed spike-and-slab priors for
polygenic risk prediction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/annotation-informed-polygenic-risk-prediction/annopred-annotation-informed-spike-and-slab-priors.md),
which gives no full reference and credits Hu Y, Lu Q, Powles R, Yao X, Yang C, Fang F, Xu X,
Zhao H, *Leveraging functional annotations in genetic risk prediction for human complex diseases*
(2017) (Methods, *Heritability partition* and *Empirical prior of effect size*) (not read;
unverified). -/
noncomputable def annotationClassPrior (S : ι → Finset (Fin M))
    (τ : {τ : ι → ℝ // ∑ k, ∑ j with k ∈ S j, τ j ≠ 0}) (p₀ : Set.Ioc (0 : ℝ) 1) (H2 : ℝ)
    (H0 : Set.Ioi (0 : ℝ))
    (hp : ∀ i, (p₀ : ℝ) * M *
        (catH2 (fun k => ∑ j with k ∈ S j, τ.1 j) (fun k j => if k ∈ S j then (1 : ℝ) else 0)
            (fun j => if i ∈ S j then 1 else 0) / (∑ k, ∑ j with k ∈ S j, τ.1 j) * H2) /
        (catSize (fun k j => if k ∈ S j then (1 : ℝ) else 0) (fun j => if i ∈ S j then 1 else 0) *
          H0) ∈ Set.Icc 0 1)
    (i : Fin M) : ProbabilityMeasure ℝ :=
  ⟨spikeSlab ((p₀ : ℝ) * M *
        (catH2 (fun k => ∑ j with k ∈ S j, τ.1 j) (fun k j => if k ∈ S j then (1 : ℝ) else 0)
            (fun j => if i ∈ S j then 1 else 0) / (∑ k, ∑ j with k ∈ S j, τ.1 j) * H2) /
        (catSize (fun k j => if k ∈ S j then (1 : ℝ) else 0) (fun j => if i ∈ S j then 1 else 0) *
          H0))
      ⟨(H0 : ℝ) / (p₀ * M), div_nonneg (le_of_lt H0.2) (mul_nonneg p₀.2.1.le M.cast_nonneg)⟩,
    isProbabilityMeasure_spikeSlab (hp i).1 (hp i).2 _⟩

/-- **Annotation-class prior, unfolded.** Let $M$ SNPs, numbered $0, \ldots, M - 1$, carry
annotation categories $S_j \subseteq \{0, \ldots, M - 1\}$, indexed by $j$ in a finite set, with
real coefficient estimates $\hat\tau_j$ whose total $\sum_k \sum_{j : k \in S_j} \hat\tau_j$ is not
zero. Let $p_0 \in (0, 1]$, $\hat H^2$ real and $H_0^2 > 0$. For a SNP $i$, let $T_i$ be the set of
SNPs $k$ with $k \in S_j$ exactly when $i \in S_j$, for every category $S_j$, $M_{T_i}$ its number
of SNPs, $\hat H_{T_i}^2 = \hat H^2 \sum_{k \in T_i} \sum_{j : k \in S_j} \hat\tau_j /
\sum_k \sum_{j : k \in S_j} \hat\tau_j$, $V = H_0^2 / (p_0 M)$ and
$p_{T_i} = p_0 M \hat H_{T_i}^2 / (M_{T_i} H_0^2)$, and suppose that $0 \le p_{T_i} \le 1$ for every
SNP $i$. For the annotation-class prior $p_{T_i} \, \mathcal N(0, V) + (1 - p_{T_i}) \, \delta_0$ of
the effect size $\beta_i$:
1. the prior is the mixture, with weights $p_{T_i}$ and $1 - p_{T_i}$, of the normal law with mean
   $0$ and variance $V$ and the point mass at $0$;
2. the expected heritability of $T_i$, the sum over the SNPs $k \in T_i$ of the expected squared
   effect sizes $\mathbb E[\beta_k^2]$, is $p_{T_i} M_{T_i} V$;
3. $p_{T_i} M_{T_i} V = \hat H_{T_i}^2$;
4. if one category $S_{j_0}$ is the whole genome $\{0, \ldots, M - 1\}$ and $\hat\tau_j = 0$ for
   every other category $S_j$, then $p_{T_i} = p_0 \hat H^2 / H_0^2$ for every SNP $i$, so every
   SNP has the same point-normal prior $p \, \mathcal N(0, V) + (1 - p) \, \delta_0$ with
   $p = p_0 \hat H^2 / H_0^2$, the point-normal prior of LDpred with causal proportion $p$ and
   heritability $M p V = \hat H^2$; when $H_0^2 = \hat H^2$, the causal proportion $p$ is $p_0$.

Source: Derived here from the repository page [Annotation-informed spike-and-slab priors for
polygenic risk prediction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/annotation-informed-polygenic-risk-prediction/annopred-annotation-informed-spike-and-slab-priors.md),
which gives no full reference and credits Hu Y, Lu Q, Powles R, Yao X, Yang C, Fang F, Xu X,
Zhao H, *Leveraging functional annotations in genetic risk prediction for human complex diseases*
(2017) (Methods, *Heritability partition* and *Empirical prior of effect size*) (not read;
unverified). -/
theorem annotationClassPrior_spec (S : ι → Finset (Fin M))
    (τ : {τ : ι → ℝ // ∑ k, ∑ j with k ∈ S j, τ j ≠ 0}) (p₀ : Set.Ioc (0 : ℝ) 1) (H2 : ℝ)
    (H0 : Set.Ioi (0 : ℝ))
    (hp : ∀ i, (p₀ : ℝ) * M *
        (catH2 (fun k => ∑ j with k ∈ S j, τ.1 j) (fun k j => if k ∈ S j then (1 : ℝ) else 0)
            (fun j => if i ∈ S j then 1 else 0) / (∑ k, ∑ j with k ∈ S j, τ.1 j) * H2) /
        (catSize (fun k j => if k ∈ S j then (1 : ℝ) else 0) (fun j => if i ∈ S j then 1 else 0) *
          H0) ∈ Set.Icc 0 1) :
    let s : Fin M → ℝ := fun k => ∑ j with k ∈ S j, τ.1 j
    let a : Fin M → ι → ℝ := fun k j => if k ∈ S j then 1 else 0
    let H2T : Fin M → ℝ := fun i => catH2 s a (a i) / (∑ k, s k) * H2
    let pT : Fin M → ℝ := fun i => p₀ * M * H2T i / (catSize a (a i) * H0)
    let V : ℝ := H0 / (p₀ * M)
    (∀ i, (annotationClassPrior S τ p₀ H2 H0 hp i : Measure ℝ) =
      ENNReal.ofReal (pT i) • gaussianReal 0 V.toNNReal +
        ENNReal.ofReal (1 - pT i) • Measure.dirac 0) ∧
    (∀ i, ∑ k with a k = a i, ∫ x, x ^ 2 ∂(annotationClassPrior S τ p₀ H2 H0 hp k : Measure ℝ) =
      pT i * catSize a (a i) * V) ∧
    (∀ i, pT i * catSize a (a i) * V = H2T i) ∧
    ∀ j₀, S j₀ = Finset.univ → (∀ j, j ≠ j₀ → τ.1 j = 0) → ∀ i, pT i = p₀ * H2 / H0 ∧
      (annotationClassPrior S τ p₀ H2 H0 hp i : Measure ℝ) =
        ENNReal.ofReal (p₀ * H2 / H0) • gaussianReal 0 V.toNNReal +
          ENNReal.ofReal (1 - p₀ * H2 / H0) • Measure.dirac 0 := by
  intro s a H2T pT V
  have hp₀ : (0 : ℝ) < p₀ := p₀.2.1
  have hH0 : (0 : ℝ) < H0 := H0.2
  have hV : 0 ≤ V := div_nonneg hH0.le (mul_nonneg hp₀.le M.cast_nonneg)
  have hunf (i : Fin M) : (annotationClassPrior S τ p₀ H2 H0 hp i : Measure ℝ) =
      ENNReal.ofReal (pT i) • gaussianReal 0 V.toNNReal +
        ENNReal.ofReal (1 - pT i) • Measure.dirac 0 := by
    rw [Real.toNNReal_of_nonneg hV]
    rfl
  -- The class size is positive and does not depend on the representative of the class.
  have hsize (i : Fin M) : (catSize a (a i) : ℝ) ≠ 0 := by
    have : 0 < catSize a (a i) := Finset.card_pos.2 ⟨i, by simp⟩
    exact_mod_cast this.ne'
  have hM (i : Fin M) : (M : ℝ) ≠ 0 := by
    have : 0 < M := lt_of_le_of_lt (Nat.zero_le _) i.2
    exact_mod_cast this.ne'
  have hmass (i : Fin M) : pT i * catSize a (a i) * V = H2T i := by
    simp only [pT, V]
    have := hsize i
    have := hM i
    field_simp
  refine ⟨hunf, fun i => ?_, hmass, fun j₀ hS0 hτ0 i => ?_⟩
  · have hk : ∀ k ∈ Finset.univ.filter (fun k => a k = a i),
        ∫ x, x ^ 2 ∂(annotationClassPrior S τ p₀ H2 H0 hp k : Measure ℝ) = pT i * V := by
      intro k hk
      have hak : a k = a i := (Finset.mem_filter.1 hk).2
      have hpk : pT k = pT i := by simp only [pT, H2T, hak]
      rw [hunf k, hpk]
      refine (integral_sq_spikeSlab (hpk ▸ (hp k).1) _).trans ?_
      rw [Real.coe_toNNReal _ hV]
    rw [Finset.sum_congr rfl hk, Finset.sum_const, nsmul_eq_mul]
    simp only [catSize]
    ring
  · have hs (k : Fin M) : s k = τ.1 j₀ := by
      simp only [s]
      rw [Finset.sum_eq_single_of_mem j₀ (by simp [hS0])]
      intro j _ hj
      exact hτ0 j hj
    have htot : (M : ℝ) * τ.1 j₀ ≠ 0 := by
      have h := τ.2
      simp only [show ∀ k, (∑ j with k ∈ S j, τ.1 j) = τ.1 j₀ from hs, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      exact h
    have hτj₀ : τ.1 j₀ ≠ 0 := right_ne_zero_of_mul htot
    have hpi : pT i = p₀ * H2 / H0 := by
      have hcat : catH2 s a (a i) = catSize a (a i) * τ.1 j₀ := by
        simp only [catH2, catSize, hs, Finset.sum_const, nsmul_eq_mul]
      have htot' : ∑ k, s k = M * τ.1 j₀ := by
        simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [pT, H2T, hcat, htot']
      have := hsize i
      have := hM i
      field_simp
    exact ⟨hpi, by rw [hunf i, hpi]⟩

end MathlibExt.Biology.StatisticalGenetics.AnnoPred
