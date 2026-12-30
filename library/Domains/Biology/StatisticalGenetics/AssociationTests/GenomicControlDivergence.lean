/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.RareVariantInference.GenomicControl
public import MathlibExt.Probability.Distributions.ChiSquare

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Genomic-control inflation under case–control population divergence

In a case–control study whose cases and controls come from two populations that have diverged by
drift, assume the allele-frequency difference $d$ at a neutral marker is centred normal with
variance $p(1-p)(2F_{ST} + 2/N)$. The statistic $N d^2/(2p(1-p))$, the trend statistic to leading
order, then has the law of $(1 + N F_{ST})$ times a chi-square variable with one degree of
freedom. The scores of such markers form a common-inflation model with that factor, whatever
their frequencies, so one division by it restores the law of a chi-square variable with one
degree of freedom.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.StatisticalGenetics.GenomicControlDivergence

open MathlibExt.Biology.StatisticalGenetics.RareVariantInference.GenomicControl
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The leading-order trend statistic under case–control divergence is an inflated chi-square.**
At a neutral biallelic marker, let $N$ chromosomes come from each of two populations that have
diverged by drift, let $p$ be the pooled allele frequency, and let $F$ be the drift variance of
each population's frequency in units of $p(1-p)$. Suppose the frequency difference $d$ between
cases and controls is centred normal with variance $p(1-p)(2F + 2/N)$. Then the statistic
$N d^2 / (2p(1-p))$ has the law of $(1 + N F)$ times a chi-square variable with one degree of
freedom: the genomic-control inflation factor is $\lambda = 1 + N F$. That dividing a marker's
statistic by $\lambda$ gives the law of a chi-square variable with one degree of freedom is a
conclusion of the common-inflation theorem for diverged markers.

The page obtains the statistic $N d^2 / (2p(1-p))$ from the Cochran–Armitage trend statistic
$N r^2$ of the marker, to leading order in the sample; that approximation is not part of this
statement, which is about $N d^2 / (2p(1-p))$ itself.

The page cites, as background for the genomic-control correction, B. Devlin and K. Roeder,
*Genomic control for association studies*, Biometrics (1999), for which the page gives no full
reference (not read; unverified).

Source: Derived here from the [genomic-control inflation page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/genomic-control/genomic-control-inflation-under-case-control-population-divergence.md),
which credits [A. L. Price, A. Helgason, S. Palsson et al., *The impact of divergence time on the
nature of population structure: an example from Iceland* (Materials and Methods, "Relationship
between the distributions of allele frequency differences and disease association
statistics")][price2009impact] (not read; unverified). -/
theorem map_trendStat_eq_chiSquare_scaled {N : ℕ} (hN : 0 < N) {p F : ℝ}
    (hp : 0 < p * (1 - p)) (hF : 0 ≤ F) {d : Ω → ℝ}
    (hd : HasLaw d (gaussianReal 0 (p * (1 - p) * (2 * F + 2 / N)).toNNReal) P) :
    P.map (fun ω => N * (d ω ^ 2 / (2 * (p * (1 - p))))) =
      (chiSquareMeasure 1).map ((1 + N * F) * ·) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlam : (0 : ℝ) < 1 + N * F := by positivity
  -- The variance of the frequency difference, positive since the marker is polymorphic.
  have hvar : (0 : ℝ) < p * (1 - p) * (2 * F + 2 / N) := by positivity
  have hvarc : ((p * (1 - p) * (2 * F + 2 / N)).toNNReal : ℝ) = p * (1 - p) * (2 * F + 2 / N) :=
    Real.coe_toNNReal _ hvar.le
  -- Dividing by the standard deviation gives a standard normal variable.
  have hS : HasLaw (fun ω => d ω / Real.sqrt (p * (1 - p) * (2 * F + 2 / N)))
      (gaussianReal 0 1) P := by
    have h := gaussianReal_div_const hd (Real.sqrt (p * (1 - p) * (2 * F + 2 / N)))
    rw [zero_div] at h
    refine ⟨h.aemeasurable, ?_⟩
    rw [h.map_eq]
    congr 1
    refine NNReal.coe_injective ?_
    push_cast [hvarc]
    rw [Real.sq_sqrt hvar.le]
    exact div_self hvar.ne'
  -- The statistic is the inflation factor times the square of that standard normal variable.
  have hfun : (fun ω => (N : ℝ) * (d ω ^ 2 / (2 * (p * (1 - p))))) =
      ((1 + (N : ℝ) * F) * ·) ∘ ((· ^ 2) ∘
        fun ω => d ω / Real.sqrt (p * (1 - p) * (2 * F + 2 / N))) := by
    funext ω
    simp only [Function.comp_apply]
    rw [div_pow, Real.sq_sqrt hvar.le]
    field_simp
    ring
  have hsq : AEMeasurable ((· ^ 2) ∘
      fun ω => d ω / Real.sqrt (p * (1 - p) * (2 * F + 2 / N))) P :=
    (measurable_id.pow_const 2).comp_aemeasurable hS.aemeasurable
  rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hsq,
    ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hS.aemeasurable, hS.map_eq,
    gaussianReal_map_sq]

/-- **Markers under divergence follow one common inflation factor.** Let $N > 0$ chromosomes
come from each of two populations that have diverged by drift, and let $F \ge 0$ be the drift
variance of each population's frequency, in units of $p(1-p)$. Let each marker $j$ of a family
have pooled allele frequency $p_j$ with $p_j(1-p_j) > 0$ and frequency difference $d_j$ centred
normal with variance $p_j(1-p_j)(2F + 2/N)$. Then the scores
$s_j = \sqrt{N}\, d_j / \sqrt{2p_j(1-p_j)}$, whose squares are the statistics of the markers,
form a common-inflation model whose inflation factor is $\lambda = 1 + N F$, the same for every
marker whatever its frequency, and each $s_j^2 / \lambda$ has the law of a chi-square variable
with one degree of freedom, so dividing by $\lambda$ restores that law.

The common factor follows by scaling a centred normal variable, and the law of
$s_j^2 / \lambda$ from `CommonInflationModel.hasLaw_sq_div` of
`MathlibExt.Biology.StatisticalGenetics.RareVariantInference.GenomicControl`.

Source: Derived here from the [genomic-control inflation page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/genomic-control/genomic-control-inflation-under-case-control-population-divergence.md),
which credits [A. L. Price, A. Helgason, S. Palsson et al., *The impact of divergence time on the
nature of population structure: an example from Iceland* (Materials and Methods, "Relationship
between the distributions of allele frequency differences and disease association
statistics")][price2009impact] (not read; unverified). -/
theorem exists_commonInflationModel {ι : Type*} {N : ℕ} (hN : 0 < N) {F : ℝ} (hF : 0 ≤ F)
    {p : ι → ℝ} (hp : ∀ j, 0 < p j * (1 - p j)) {d : ι → Ω → ℝ}
    (hd : ∀ j, HasLaw (d j) (gaussianReal 0 (p j * (1 - p j) * (2 * F + 2 / N)).toNNReal) P) :
    ∃ G : CommonInflationModel P ι, (G.lam : ℝ) = 1 + N * F ∧
      G.score = (fun j ω => Real.sqrt N / Real.sqrt (2 * (p j * (1 - p j))) * d j ω) ∧
      ∀ j, HasLaw (fun ω => G.score j ω ^ 2 / G.lam) (chiSquareMeasure 1) P := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlam : (0 : ℝ) < 1 + (N : ℝ) * F := by positivity
  have hcoe : ((1 + (N : ℝ) * F).toNNReal : ℝ) = 1 + N * F := Real.coe_toNNReal _ hlam.le
  -- Scaling the frequency difference of a marker gives a score with the common variance.
  have hscore : ∀ j, HasLaw (fun ω => Real.sqrt N / Real.sqrt (2 * (p j * (1 - p j))) * d j ω)
      (gaussianReal 0 (1 + (N : ℝ) * F).toNNReal) P := by
    intro j
    have hpj := hp j
    have hroot : (0 : ℝ) < Real.sqrt (2 * (p j * (1 - p j))) := Real.sqrt_pos.mpr (by linarith)
    have h := gaussianReal_const_mul (hd j) (Real.sqrt N / Real.sqrt (2 * (p j * (1 - p j))))
    rw [mul_zero] at h
    refine ⟨h.aemeasurable, ?_⟩
    rw [h.map_eq]
    congr 1
    refine NNReal.coe_injective ?_
    push_cast [hcoe, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ p j * (1 - p j) *
      (2 * F + 2 / N))]
    rw [div_pow, Real.sq_sqrt hN'.le, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * (p j * (1 - p j)))]
    rw [div_mul_eq_mul_div, mul_comm (p j * (1 - p j)) (2 * F + 2 / (N : ℝ)), ← mul_assoc,
      mul_comm (N : ℝ) (2 * F + 2 / (N : ℝ)), mul_assoc,
      mul_div_assoc, mul_div_mul_right _ _ hpj.ne']
    field_simp
    ring
  refine ⟨{ lam := (1 + (N : ℝ) * F).toNNReal
            lam_ne_zero := by
              simp only [ne_eq, Real.toNNReal_eq_zero, not_le]
              exact hlam
            score := fun j ω => Real.sqrt N / Real.sqrt (2 * (p j * (1 - p j))) * d j ω
            hasLaw_score := hscore }, hcoe, rfl, fun j => ?_⟩
  exact CommonInflationModel.hasLaw_sq_div _ j

end Domains.Biology.StatisticalGenetics.GenomicControlDivergence
