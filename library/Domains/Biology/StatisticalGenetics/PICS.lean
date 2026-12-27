/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Topology.UnitInterval

/-!
# PICS: probabilistic identification of causal SNPs from a lead association

The signal model and the posterior of the PICS fine-mapping method of Farh, Marson, Zhu et al.
If SNP `B` is causal with association signal `s = -log₁₀ P`, the signal at a SNP whose absolute
correlation with `B` is `r` is modeled as normal with mean `r² s` and standard deviation
`√(1 - r ^ k) √s / 2`, where `k = 6.4` is the source's empirical constant. Given the likelihoods
`P(A lead | B causal)` of the observed lead SNP `A` over a finite candidate set, the posterior
probability that `B` is causal is Bayes' rule with equal prior probabilities: proportional to the
likelihood and normalized over the candidates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Domains.Biology.StatisticalGenetics.PICS

-- The source's empirical constant `k = 6.4`.
noncomputable def ldExponent : ℝ := 32 / 5

-- The standard deviation `√(1 - r ^ k) √s / 2` of the signal at a SNP with absolute correlation
-- `r` to a causal SNP of signal `s`.
noncomputable def signalSD (r : I) (s : ℝ≥0) : ℝ :=
  Real.sqrt (1 - (r : ℝ) ^ ldExponent) * Real.sqrt s / 2

-- The prior: every candidate is causal with the same probability.
noncomputable def uniformPrior (ι : Type*) [Fintype ι] [MeasurableSpace ι] : Measure ι :=
  Measure.uniformOfFinset (Finset.univ : Finset ι)

-- The prior reweighted by the likelihood `P(A lead | B causal)` of the observed lead event.
noncomputable def weightedPrior {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (likelihood : ι → I) : Measure ι :=
  (uniformPrior ι).withDensity fun B => ENNReal.ofReal (likelihood B)

-- The laws the model gives: the signal law at each absolute correlation `r` with a causal SNP of
-- signal `s`, the prior over the candidates, and the posterior given the lead event.
structure Model (ι : Type*) [MeasurableSpace ι] where
  signalLaw : I → ℝ≥0 → ProbabilityMeasure ℝ
  prior : ProbabilityMeasure ι
  posterior : ProbabilityMeasure ι

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem uniformPrior_singleton (B : ι) :
    uniformPrior ι {B} = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  rw [uniformPrior, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ B),
    Finset.card_univ]

theorem weightedPrior_singleton (likelihood : ι → I) (B : ι) :
    weightedPrior likelihood {B} =
      ENNReal.ofReal (likelihood B) * (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  rw [weightedPrior, withDensity_apply _ (measurableSet_singleton B), lintegral_singleton,
    uniformPrior_singleton]

theorem weightedPrior_univ (likelihood : ι → I) :
    weightedPrior likelihood Set.univ =
      ENNReal.ofReal (∑ B, (likelihood B : ℝ)) * (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  rw [weightedPrior, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun B _ => (likelihood B).2.1,
    Finset.sum_mul]
  simp_rw [uniformPrior_singleton]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem nonempty_of_sum_pos {likelihood : ι → I} (h : 0 < ∑ B, (likelihood B : ℝ)) :
    Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  simp at h

theorem isProbabilityMeasure_uniformPrior [Nonempty ι] :
    IsProbabilityMeasure (uniformPrior ι) := by
  constructor
  rw [uniformPrior, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self, Finset.card_univ, Fintype.card_ne_zero]

theorem weightedPrior_univ_ne_zero {likelihood : ι → I} (h : 0 < ∑ B, (likelihood B : ℝ)) :
    weightedPrior likelihood Set.univ ≠ 0 := by
  rw [weightedPrior_univ]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 h).ne' (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))

theorem weightedPrior_univ_ne_top {likelihood : ι → I} (h : 0 < ∑ B, (likelihood B : ℝ)) :
    weightedPrior likelihood Set.univ ≠ ∞ := by
  have := nonempty_of_sum_pos h
  rw [weightedPrior_univ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))

/-- **PICS: probabilistic identification of causal SNPs from a lead association.** Consider a
locus with a lead SNP $A$ and a finite set $\iota$ of candidate SNPs; the source considers the SNPs
with $r^2 > 0.5$ to the lead.

*Signal model.* If SNP $B$ is causal with association signal $s = -\log_{10} P \ge 0$, the signal
at a SNP whose correlation coefficient with $B$ has absolute value $r \in [0, 1]$ (so $r^2$ is the
usual LD measure) is normal, `signalLaw r s` $= \mathcal{N}(m, \sigma^2)$, with

$$m = r^2 s, \qquad \sigma = \frac{\sqrt{1 - r^k}\,\sqrt{s}}{2},$$

where $k = 6.4$ is the source's empirical constant, fitted to permutation simulations, and $r^k$ is
the real power. The source fits $\sigma$ only for SNPs with $r^2 > 0.5$ to the causal SNP; the model
uses the same formula for every $r \in [0, 1]$, as the page states it. The linear scaling of the
mean with $r^2$ is part of the model; it is not proved here.

*Posterior.* `likelihood B` $\in [0, 1]$ is $P(A\ \text{lead} \mid B\ \text{causal})$, the
probability that $A$ is the top SNP of the locus when $B$ is causal; in the permutation-based
version, it is the fraction of simulations with the causal signal fixed at $B$ in which $A$ is the
top SNP. Every candidate has the same prior probability $1/|\iota|$ of being causal (`prior`). The
posterior $P(B\ \text{causal} \mid A\ \text{lead})$ (`posterior`) is Bayes' rule: the prior
reweighted by the likelihood and normalized by the evidence

$$P(A\ \text{lead}) = \sum_B P(B\ \text{causal})\,P(A\ \text{lead} \mid B\ \text{causal}),$$

so that the probabilities sum to $1$ over the candidates. The normalization needs positive
evidence, which is assumed here: some candidate gives the lead event positive likelihood.
`posterior_singleton` gives the posterior in closed form.

Source: K. K.-H. Farh, A. Marson, J. Zhu et al., *Genetic and epigenetic fine mapping of causal
autoimmune disease variants*, Nature 518 (2015), 337–343, Methods, "Probabilistic Identification of
Causal SNPs (PICS)", doi:10.1038/nature13835. -/
noncomputable def model (likelihood : ι → I) (hevidence : 0 < ∑ B, (likelihood B : ℝ)) :
    Model ι :=
  haveI := nonempty_of_sum_pos hevidence
  haveI := isProbabilityMeasure_uniformPrior (ι := ι)
  haveI := cond_isProbabilityMeasure_of_finite (weightedPrior_univ_ne_zero hevidence)
    (weightedPrior_univ_ne_top hevidence)
  { signalLaw := fun r s => ⟨gaussianReal ((r : ℝ) ^ 2 * s) ⟨signalSD r s ^ 2, sq_nonneg _⟩,
      instIsProbabilityMeasureGaussianReal _ _⟩
    prior := ⟨uniformPrior ι, inferInstance⟩
    posterior := ⟨(weightedPrior likelihood)[|Set.univ], inferInstance⟩ }

/-- With equal prior probabilities, the PICS posterior probability that candidate $B$ is causal is
its likelihood divided by the total likelihood,

$$P(B\ \text{causal} \mid A\ \text{lead}) =
  \frac{P(A\ \text{lead} \mid B\ \text{causal})}{\sum_C P(A\ \text{lead} \mid C\ \text{causal})},$$

whenever the total is positive. Source: Farh et al. (2015), Methods, "Probabilistic Identification
of Causal SNPs (PICS)", for the proportionality under equal priors and the normalization; the
identity is derived here from Bayes' rule with the uniform prior. -/
theorem posterior_singleton (likelihood : ι → I) (hevidence : 0 < ∑ B, (likelihood B : ℝ))
    (B : ι) :
    ((model likelihood hevidence).posterior {B} : ℝ) =
      (likelihood B : ℝ) / ∑ C, (likelihood C : ℝ) := by
  have := nonempty_of_sum_pos hevidence
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  change ((weightedPrior likelihood)[|Set.univ] {B}).toReal = _
  rw [cond_apply MeasurableSet.univ, Set.univ_inter, ENNReal.toReal_mul, ENNReal.toReal_inv,
    weightedPrior_univ, weightedPrior_singleton, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (likelihood B).2.1, ENNReal.toReal_ofReal hevidence.le,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  field_simp

end Domains.Biology.StatisticalGenetics.PICS
