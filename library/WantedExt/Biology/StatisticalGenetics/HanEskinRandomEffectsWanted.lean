/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.AssociationTests.FixedEffectsMetaAnalysis
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Han–Eskin random-effects meta-analysis

Independent study estimates `x i` of one effect have known positive sampling variances `v i` and
an unknown nonnegative between-study variance `τ²`, so that `x i` is modelled as a draw from
`N(μ, v i + τ²)`. The Han–Eskin test takes no association together with no heterogeneity,
`μ = 0` and `τ² = 0`, as its null hypothesis, and leaves `μ` free and `τ²` nonnegative under the
alternative. Its statistic is minus twice the logarithm of the resulting likelihood ratio
(`hanEskinStatistic`), the alternative being maximized over the closed half-plane
`hanEskinParams`, so that a maximizer on the boundary `τ² = 0` counts. `hardyThompsonUpdate` is
the source's Hardy–Thompson update of the between-study variance, truncated at zero so that its
values stay in that half-plane; at a maximizing pair, `τ²` is a fixed point of it.

## References

* B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
  meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
  Material and Methods, "New RE Approach", Equation (6),
  https://doi.org/10.1016/j.ajhg.2011.04.014.
* S. G. Self and K.-Y. Liang, "Asymptotic properties of maximum likelihood estimators and
  likelihood ratio tests under nonstandard conditions", J. Amer. Statist. Assoc. 82 (1987),
  605–610.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace WantedExt.Biology.StatisticalGenetics.HanEskinRandomEffectsWanted

open WantedExt.Biology.FixedEffectsMetaAnalysisWanted
open WantedExt.Probability.Statistics.DerSimonianLairdWanted

/-- The Han–Eskin parameter set: an unrestricted mean `p.1` and a nonnegative between-study
variance `p.2`.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "New RE Approach", https://doi.org/10.1016/j.ajhg.2011.04.014. -/
def hanEskinParams : Set (ℝ × ℝ) := {p | 0 ≤ p.2}

/-- The Gaussian likelihood of study estimates `x` with sampling variances `v` at a parameter
pair `p = (μ, τ²)`: the product over studies of the `N(μ, v i + τ²)` densities at `x i`, which
is `gaussianLikelihood v τ² x μ`.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "New RE Approach", https://doi.org/10.1016/j.ajhg.2011.04.014. -/
noncomputable def hanEskinLikelihood {k : ℕ} (v : Fin k → ℝ) (x : Fin k → ℝ) (p : ℝ × ℝ) : ℝ :=
  gaussianLikelihood v p.2 x p.1

/-- The likelihood maximized over the Han–Eskin parameter set.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "New RE Approach", https://doi.org/10.1016/j.ajhg.2011.04.014. -/
noncomputable def hanEskinMaxLikelihood {k : ℕ} (v : Fin k → ℝ) (x : Fin k → ℝ) : ℝ :=
  sSup (hanEskinLikelihood v x '' hanEskinParams)

/-- The Han–Eskin likelihood ratio `λ`: the likelihood at `μ = 0`, `τ² = 0` over the likelihood
maximized over the parameter set.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "New RE Approach", https://doi.org/10.1016/j.ajhg.2011.04.014. -/
noncomputable def hanEskinLikelihoodRatio {k : ℕ} (v : Fin k → ℝ) (x : Fin k → ℝ) : ℝ :=
  hanEskinLikelihood v x (0, 0) / hanEskinMaxLikelihood v x

/-- The Han–Eskin statistic, minus twice the logarithm of the likelihood ratio, written
`S_New` by the source.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "New RE Approach", Equation (6),
https://doi.org/10.1016/j.ajhg.2011.04.014. -/
noncomputable def hanEskinStatistic {k : ℕ} (v : Fin k → ℝ) (x : Fin k → ℝ) : ℝ :=
  -2 * Real.log (hanEskinLikelihoodRatio v x)

/-- The source's displayed expression for its statistic at an estimate pair `(m, τsq)`:
`∑ i, log (v i / (v i + τsq)) + ∑ i, x i ^ 2 / v i - ∑ i, (x i - m) ^ 2 / (v i + τsq)`.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "New RE Approach", Equation (6),
https://doi.org/10.1016/j.ajhg.2011.04.014. -/
noncomputable def hanEskinFormula {k : ℕ} (v : Fin k → ℝ) (x : Fin k → ℝ) (m τsq : ℝ) : ℝ :=
  (∑ i, Real.log (v i / (v i + τsq))) + (∑ i, x i ^ 2 / v i)
    - ∑ i, (x i - m) ^ 2 / (v i + τsq)

/-- The Hardy–Thompson update of the between-study variance from the iterate `τsq`, before
truncation: the average of `(x i - m) ^ 2 - v i` weighted by `(v i + τsq)⁻²`, where
`m = pooledEstimate v τsq x` is the updated mean.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "New RE Approach", the update displayed before Equation (6),
https://doi.org/10.1016/j.ajhg.2011.04.014. -/
noncomputable def hardyThompsonRaw {k : ℕ} (v : Fin k → ℝ) (x : Fin k → ℝ) (τsq : ℝ) : ℝ :=
  (∑ i, ((x i - pooledEstimate v τsq x) ^ 2 - v i) / (v i + τsq) ^ 2) /
    ∑ i, ((v i + τsq) ^ 2)⁻¹

/-- The Hardy–Thompson update truncated at zero, which keeps its values in the parameter set.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "New RE Approach", which displays this update without the truncation at
zero; the truncation is introduced here. https://doi.org/10.1016/j.ajhg.2011.04.014 -/
noncomputable def hardyThompsonUpdate {k : ℕ} (v : Fin k → ℝ) (x : Fin k → ℝ) (τsq : ℝ) : ℝ :=
  max 0 (hardyThompsonRaw v x τsq)

/-- The upper-tail probability at `t` of the equal mixture of `χ²₁` and `χ²₂`, that is
`(P(χ²₁ > t) + P(χ²₂ > t)) / 2`.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "New RE Approach", the paragraph after Equation (6),
https://doi.org/10.1016/j.ajhg.2011.04.014. -/
noncomputable def chiSquareMixtureSurvival (t : ℝ) : ℝ :=
  ((chiSquareSurvival 1 t).toReal + (chiSquareSurvival 2 t).toReal) / 2

/-- **Han–Eskin random-effects meta-analysis** (Han and Eskin 2011, "New RE Approach",
Equation (6)).

Finitely many, at least one, study estimates `x i` with known positive sampling variances `v i`
are modelled by `N(μ, v i + τ²)`, and no association together with no heterogeneity, `μ = 0` and
`τ² = 0`, is tested against `μ` unrestricted and `τ² ≥ 0`. The nonempty study family and the
strictly positive sampling variances are the Gaussian model's background conditions.

Conclusions:

* the likelihood attains its maximum over the parameter set, a maximizer on the boundary
  `τ² = 0` included;
* at every maximizing pair `(μ̂, τ̂²)`: the statistic equals the source's displayed expression
  `hanEskinFormula v x μ̂ τ̂²`; the mean `μ̂` is the inverse-total-variance weighted mean
  `pooledEstimate v τ̂² x`; and `τ̂²` is a fixed point of the zero-truncated Hardy–Thompson
  update, which is the sense in which that iteration computes the pair;
* when `τ̂² = 0`, the mean `μ̂` is the inverse-variance weighted mean and the statistic is the
  square of the fixed-effects z statistic `zStatistic v 0 x`;
* the truncation is needed: with every sampling variance `1` and every estimate equal to one
  value `c`, the untruncated update returns `-1` from every nonnegative iterate, outside the
  parameter set, while `(c, 0)` maximizes the likelihood;
* asymptotic null law: for independent null estimates `X i` with law `N(0, V i)` whose
  variances lie in `[lo, hi]` with `lo > 0`, the upper-tail probability of the statistic of the
  first `n` studies converges, at every threshold, to that of the equal mixture of `χ²₁` and
  `χ²₂`, the limit law being given by its upper-tail probabilities. Under the null, `μ = 0` is
  an interior point of `ℝ` while `τ² = 0` is the boundary point of `[0, ∞)`, the nonstandard
  situation of Self and Liang (1987); the uniform bounds on the sampling variances stand for
  that theory's regularity conditions, which the source's appeal to it leaves implicit.

The source does not prove the first conclusion, the fixed-point property of the second, or the
fourth: the update it displays carries no truncation at zero. It asserts the limit law of the
fifth by appeal to Self and Liang (1987), without proof and without conditions on the sampling
variances.

Not asserted: that the Hardy–Thompson iteration converges to a maximizer, from the
DerSimonian–Laird starting value or any other, which is a claim about an algorithm's
trajectory rather than about the maximizers; and the source's simulated null tables with its
finding that the asymptotic p-value is conservative in the genome-wide tail for few studies,
which are simulation results.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "New RE Approach", Equation (6),
https://doi.org/10.1016/j.ajhg.2011.04.014. -/
public theorem_wanted hanEskin_randomEffects (k : ℕ) (hk : 0 < k) (v : Fin k → ℝ)
    (hv : ∀ i, 0 < v i) (x : Fin k → ℝ) :
    (∃ p ∈ hanEskinParams, IsMaxOn (hanEskinLikelihood v x) hanEskinParams p) ∧
    (∀ p ∈ hanEskinParams, IsMaxOn (hanEskinLikelihood v x) hanEskinParams p →
      hanEskinStatistic v x = hanEskinFormula v x p.1 p.2 ∧
      p.1 = pooledEstimate v p.2 x ∧
      p.2 = hardyThompsonUpdate v x p.2 ∧
      (p.2 = 0 →
        p.1 = (∑ i, (v i)⁻¹ * x i) / ∑ i, (v i)⁻¹ ∧
        hanEskinStatistic v x = zStatistic v 0 x ^ 2)) ∧
    (∀ c : ℝ, (∀ i, v i = 1) → (∀ i, x i = c) →
      (∀ τsq : ℝ, 0 ≤ τsq → hardyThompsonRaw v x τsq = -1) ∧
      IsMaxOn (hanEskinLikelihood v x) hanEskinParams (c, 0)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (V : ℕ → ℝ) (X : ℕ → Ω → ℝ) (lo hi : ℝ), 0 < lo → (∀ i, V i ∈ Set.Icc lo hi) →
      (∀ i, HasLaw (X i) (gaussianReal 0 (Real.toNNReal (V i))) P) → iIndepFun X P →
      ∀ t : ℝ,
        Tendsto (fun n : ℕ => P.real
            {ω | t < hanEskinStatistic (fun i : Fin n => V i) (fun i : Fin n => X i ω)})
          atTop (𝓝 (chiSquareMixtureSurvival t)))

end WantedExt.Biology.StatisticalGenetics.HanEskinRandomEffectsWanted
