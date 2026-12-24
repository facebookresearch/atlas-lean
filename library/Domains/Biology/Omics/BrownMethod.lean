/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MetaAnalysis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Brown's method for combining dependent p-values

Brown's method combines `k ≥ 1` one-sided p-values for the same gene from `k` data sources,
each uniform on `(0, 1)` under the null but possibly dependent. When the null variance of
Fisher's statistic `X = -2 ∑ log pᵢ` is positive, it approximates the null law of `X` by a scaled
chi-square law `c χ²_f` with the same first two moments, where `c > 0` and `f > 0`, and reports
the probability that `χ²_f` exceeds `X / c`.

## Main definitions

* `Domains.Biology.Omics.BrownMethod.brownPValue κ p`: Brown's combined p-value of the p-values
  `p` with null covariances `κ`, when `k ≥ 1` and `fisherVariance κ > 0`.

## Conventions

* `κ i j` is the null covariance of `-2 log pᵢ` and `-2 log pⱼ`, an input of the definition.
* `χ²_f` is the gamma law with shape `f / 2` and rate `1 / 2`, for positive real `f`.
* The definitions are total, with `x / 0 = 0`: they return a real number for every `k`, `κ` and
  `p`, which is Brown's scale, degrees of freedom or p-value only when `k ≥ 1` and
  `fisherVariance κ > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Statistics.MetaAnalysis

namespace Domains.Biology.Omics.BrownMethod

variable {k : ℕ}

-- The null mean `E X = 2k` of Fisher's statistic of `k` p-values.
@[nolint docBlame]
def fisherMean (k : ℕ) : ℝ := 2 * k

-- The null variance `Var X = 4k + 2 ∑_{i < j} κ i j` of Fisher's statistic, for the null
-- covariances `κ i j` of `-2 log pᵢ` and `-2 log pⱼ`.
@[nolint docBlame]
def fisherVariance (κ : Fin k → Fin k → ℝ) : ℝ :=
  4 * k + 2 * ∑ i, ∑ j ∈ Finset.Ioi i, κ i j

-- The scale `c = Var X / (2 E X)` of Brown's approximating law.
@[nolint docBlame]
noncomputable def scale (κ : Fin k → Fin k → ℝ) : ℝ := fisherVariance κ / (2 * fisherMean k)

-- The degrees of freedom `f = 2 (E X)² / Var X` of Brown's approximating law.
@[nolint docBlame]
noncomputable def dof (κ : Fin k → Fin k → ℝ) : ℝ := 2 * fisherMean k ^ 2 / fisherVariance κ

/-- **Brown's method for combining dependent p-values.** Let $k \ge 1$ and let $p_1, \dots, p_k$
be one-sided p-values for the same gene from $k$ data sources, each uniform on $(0, 1)$ under the
null but possibly dependent, and let

$$X = -2 \sum_{i=1}^{k} \log p_i$$

be Fisher's statistic. Brown's method uses its null moments

$$\mathbb{E} X = 2k, \qquad \operatorname{Var} X = 4k + 2 \sum_{i<j} \kappa_{ij},$$

where $\kappa_{ij} = \operatorname{Cov}(-2 \log p_i, -2 \log p_j)$ under the null. When
$\operatorname{Var} X > 0$, it approximates the null law of $X$ by a scaled chi-square law
$c\,\chi^2_f$ with the same first two moments, where $\chi^2_f$ is the gamma law with shape $f/2$
and rate $1/2$:

$$c = \frac{\operatorname{Var} X}{2\, \mathbb{E} X}, \qquad
f = \frac{2\, (\mathbb{E} X)^2}{\operatorname{Var} X}, \qquad
p_{\mathrm{Brown}} = \Pr\bigl(\chi^2_f > X / c\bigr).$$

Then $c > 0$ and $f > 0$. With independent sources, $c = 1$ and $f = 2k$, which recovers Fisher's
test; positive dependence gives $c > 1$ and $f < 2k$, with the same mean $c f = 2k$.

The definition is total, with $x / 0 = 0$: it returns a real number for every $k$, every real
$\kappa_{ij}$ and every real $p_i$, which is Brown's p-value only when $k \ge 1$ and
$\operatorname{Var} X > 0$.

The encoding of Brown's p-value as a function of the p-values and the null covariances is
introduced here.

Source: as defined on the repository page [Brown's method for combining dependent p-values](https://github.com/facebookresearch/atlas-lean/blob/71635e454776b13c42fc79db007da51fdac50e7b/graph/roadmap/Biology/bioinformatics/statistical-models-of-genomic-data/allelic-imbalance-overdispersion/sequencing-and-omics-statistics/integrative-pathway-enrichment/brown-method-for-combining-dependent-p-values.md),
which credits M. Paczkowska et al., *Integrative pathway enrichment analysis of multivariate omics
data* (2020, Methods) and M. B. Brown, *A method for combining non-independent, one-sided tests
of significance* (1975) (not read; unverified). -/
noncomputable def brownPValue (κ : Fin k → Fin k → ℝ) (p : Fin k → ℝ) : ℝ :=
  (gammaMeasure (dof κ / 2) (1 / 2)).real (Ioi (fisherStatistic p / scale κ))

-- With independent sources (no null covariance), the scale is `1` and the degrees of freedom
-- are `2k`.
theorem scale_eq_one_and_dof_eq_of_cov_zero (hk : 0 < k) (κ : Fin k → Fin k → ℝ)
    (hκ : ∀ i j, i < j → κ i j = 0) : scale κ = 1 ∧ dof κ = 2 * k := by
  have hsum : ∑ i, ∑ j ∈ Finset.Ioi i, κ i j = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => hκ i j (Finset.mem_Ioi.1 hj)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [scale, dof, fisherVariance, fisherMean, hsum, mul_zero, add_zero]
  constructor
  · field_simp
    ring
  · field_simp
    ring

-- With independent sources, Brown's p-value is Fisher's p-value `Pr(χ²_{2k} > X)`.
theorem brownPValue_eq_fisher_of_cov_zero (hk : 0 < k) (κ : Fin k → Fin k → ℝ)
    (hκ : ∀ i j, i < j → κ i j = 0) (p : Fin k → ℝ) :
    brownPValue κ p = (chiSquareSurvival (2 * k) (fisherStatistic p)).toReal := by
  obtain ⟨hc, hf⟩ := scale_eq_one_and_dof_eq_of_cov_zero hk κ hκ
  simp only [brownPValue, chiSquareSurvival, chiSquareMeasure, hc, hf, div_one, Measure.real,
    Nat.cast_mul, Nat.cast_ofNat]

-- Positive dependence (a positive sum of null covariances) gives a scale above `1`.
theorem one_lt_scale (κ : Fin k → Fin k → ℝ) (hκ : 0 < ∑ i, ∑ j ∈ Finset.Ioi i, κ i j) :
    1 < scale κ := by
  have hk : (0 : ℝ) < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hκ
    · exact_mod_cast h
  rw [scale, fisherVariance, fisherMean, one_lt_div (by positivity)]
  linarith

-- Positive dependence gives fewer than `2k` degrees of freedom.
theorem dof_lt (κ : Fin k → Fin k → ℝ) (hκ : 0 < ∑ i, ∑ j ∈ Finset.Ioi i, κ i j) :
    dof κ < 2 * k := by
  have hk : (0 : ℝ) < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hκ
    · exact_mod_cast h
  rw [dof, fisherVariance, fisherMean, div_lt_iff₀ (by positivity)]
  nlinarith

-- The approximating law keeps the mean: `c f = 2k` whenever the null variance is nonzero.
theorem scale_mul_dof (hk : 0 < k) (κ : Fin k → Fin k → ℝ) (hV : fisherVariance κ ≠ 0) :
    scale κ * dof κ = 2 * k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [scale, dof, fisherMean]
  field_simp

end Domains.Biology.Omics.BrownMethod
