/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Quantile

/-!
# Decision-theoretic estimation of posterior ensembles

The data are held fixed, so a probability measure `μ` denotes the joint posterior law on a
sample space. The coordinates of a finite real ensemble are random variables on that space.
No independence of the coordinates is assumed.
-/

@[expose] public section

namespace ProbabilityTheory.PosteriorEnsemble

open MeasureTheory Set
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

local notation "mean" => Finset.expect Finset.univ

/-- The empirical variance with divisor `n`, not `n - 1`; it is zero for the empty ensemble. -/
def spread (x : Fin n → ℝ) : ℝ := mean (fun i ↦ (x i - mean x) ^ 2)

/-- The vector of means of the individual coordinates under the fixed posterior `μ`. -/
def posteriorMeans (μ : Measure Ω) (θ : Ω → Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∫ ω, θ ω i ∂μ

/-- Posterior expectation of the unnormalized sum of squared coordinate errors. -/
def squaredErrorRisk (μ : Measure Ω) (θ : Ω → Fin n → ℝ) (d : Fin n → ℝ) : ℝ :=
  ∫ ω, ∑ i, (θ ω i - d i) ^ 2 ∂μ

/-- For an ensemble of at least two square-integrable coordinates, the posterior expected
empirical variance is the empirical variance of the posterior means plus the average posterior
variance of the centered coordinates. The latter is the average marginal variance minus the
variance of the random ensemble mean. These two identities use the centered covariance trace
in M. J. Kim and Y.-H. Kim (2013), §2.1, Eq. (2.1), https://doi.org/10.5351/CSAM.2013.20.4.321.

The expected empirical variance is at least the spread of the means, with equality exactly
when every centered coordinate is posterior-almost surely constant. Its constant is then its
centered posterior mean. This is the Ghosh–Louis inequality and equality case in Ginestet,
arXiv:1105.5004v6, §2.2.4, Theorem 1 and Eq. (2.39). The vector of posterior means minimizes
summed squared error over all real vectors (ibid., §2.2.3). The hypothesis `_hn` preserves
Ginestet's range `n ≥ 2`; for fewer than two coordinates all the spread terms vanish. -/
public theorem_wanted posteriorMeans_underdispersion (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : Ω → Fin n → ℝ) (_hn : 2 ≤ n) (hθ : ∀ i, MemLp (fun ω ↦ θ ω i) 2 μ) :
    let m := posteriorMeans μ θ
    let centered := fun i ω ↦ θ ω i - mean (θ ω)
    let gap := mean (fun i ↦ variance (centered i) μ)
    let expectedSpread := ∫ ω, spread (θ ω) ∂μ
    expectedSpread = spread m + gap ∧
      gap = mean (fun i ↦ variance (fun ω ↦ θ ω i) μ) - variance (fun ω ↦ mean (θ ω)) μ ∧
      spread m ≤ expectedSpread ∧
      (expectedSpread = spread m ↔ ∀ i, ∀ᵐ ω ∂μ, centered i ω = m i - mean m) ∧
      IsMinOn (squaredErrorRisk μ θ) univ m

/-- Constrained Bayes estimation for square-integrable ensemble coordinates and nonconstant
posterior means. The decision vector is feasible (its empirical mean and variance equal the
posterior expectations of those statistics) and minimizes posterior summed squared error among
feasible vectors. It stretches the posterior means around their mean by a factor at least one.

Ginestet, arXiv:1105.5004v6, §2.4.1, Theorem 2 and Eqs. (2.51)–(2.53), describe the
constrained loss and affine estimator. The moment constraints and the corrected stretch using
the average variance of the *centered* coordinates follow M. J. Kim and Y.-H. Kim,
*Constrained Bayes and Empirical Bayes Estimator Applications in Insurance Pricing*, Eq. (1.2),
Eq. (1.3) and §2.1, Eqs. (2.1)–(2.2), https://doi.org/10.5351/CSAM.2013.20.4.321. -/
public theorem_wanted constrainedBayesEstimator_isMinOn (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : Ω → Fin n → ℝ) (hθ : ∀ i, MemLp (fun ω ↦ θ ω i) 2 μ)
    (hne : ∃ i j, posteriorMeans μ θ i ≠ posteriorMeans μ θ j) :
    let m := posteriorMeans μ θ
    let gap := mean (fun i ↦ variance (fun ω ↦ θ ω i - mean (θ ω)) μ)
    let stretch := Real.sqrt (1 + gap / spread m)
    let d := fun i ↦ stretch * m i + (1 - stretch) * mean m
    let feasible : Set (Fin n → ℝ) := {x |
      mean x = (∫ ω, mean (θ ω) ∂μ) ∧ spread x = (∫ ω, spread (θ ω) ∂μ)}
    1 ≤ stretch ∧ d ∈ feasible ∧ IsMinOn (squaredErrorRisk μ θ) feasible d

/-- Ginestet's weighted threshold classification loss (Eq. (4.3)), averaged over the
coordinates. The false positive indicator (`xᵢ ≤ C < dᵢ`) is weighted by `p`, and the
false negative indicator (`dᵢ ≤ C < xᵢ`) is weighted by `1 - p`. -/
def weightedThresholdLoss (p C : ℝ) (x d : Fin n → ℝ) : ℝ :=
  mean (fun i ↦ p * (if x i ≤ C ∧ C < d i then 1 else 0) +
    (1 - p) * (if C < x i ∧ d i ≤ C then 1 else 0))

/-- The posterior integral of the weighted threshold classification loss. -/
def weightedThresholdRisk (μ : Measure Ω) (θ : Ω → Fin n → ℝ) (p C : ℝ)
    (d : Fin n → ℝ) : ℝ :=
  ∫ ω, weightedThresholdLoss p C (θ ω) d ∂μ

/-- Weighted threshold classification (Ginestet, arXiv:1105.5004v6, §4.2.1, Proposition 1,
Corollary 1 and Eqs. (4.1)–(4.9)). For a nonempty ensemble with posterior-measurable
coordinates, a decision must classify a coordinate above `C` if its posterior probability of
exceeding `C` is greater than `p`, and below or at `C` if that probability is less than `p`.
At equality either decision minimizes the risk. This applies at both endpoint weights.
For `0 < p < 1`, the vector of lower posterior `(1 - p)`-quantiles is optimal, including
posterior medians at `p = 1/2`. There are at least two real decision vectors attaining the
minimum. At the endpoints the classification rule is meaningful even when the corresponding
endpoint quantile is not a finite real, so the totalized `cdfQuantile` is not used there.
The hypothesis `_hp` retains the source's range for the weights: the risk comparison itself
uses only the ordering of `p` and the posterior probability, and the quantile clause has its
own interior-level hypothesis. -/
public theorem_wanted weightedThresholdRisk_optimal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : Ω → Fin n → ℝ) (hn : 0 < n) (hθ : ∀ i, AEMeasurable (fun ω ↦ θ ω i) μ)
    (p C : ℝ) (_hp : p ∈ Icc (0 : ℝ) 1) :
    let risk := weightedThresholdRisk μ θ p C
    (∀ d, IsMinOn risk univ d ↔ ∀ i,
      (p < μ.real {ω | C < θ ω i} → C < d i) ∧
      (μ.real {ω | C < θ ω i} < p → d i ≤ C)) ∧
      (p ∈ Ioo (0 : ℝ) 1 →
        IsMinOn risk univ (fun i ↦ cdfQuantile (μ.map (fun ω ↦ θ ω i)) (1 - p))) ∧
      ∃ d₁ d₂, d₁ ≠ d₂ ∧ IsMinOn risk univ d₁ ∧ IsMinOn risk univ d₂

/-- True percentile rank from Ginestet Eqs. (2.40)–(2.41): the number of coordinates at or
below `x i`, divided by `n + 1`. Tied values receive the largest rank of their tied group. -/
def percentileRank (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((Finset.univ.filter (fun j ↦ x j ≤ x i)).card : ℝ) / ((n : ℝ) + 1)

/-- Percentile corresponding to a zero-based rank position `r`, namely `(r + 1)/(n + 1)`. -/
def positionPercentile (r : Fin n) : ℝ := ((r.val : ℝ) + 1) / ((n : ℝ) + 1)

/-- A percentile is above the cutoff if it is at least `γ` in the inclusive convention,
and strictly above `γ` in the strict convention. -/
def isAbove (inclusive : Bool) (γ x : ℝ) : Prop := if inclusive then γ ≤ x else γ < x

/-- The posterior probability that the true percentile rank of coordinate `i` meets the
selected cutoff rule. -/
def rankExceedance (μ : Measure Ω) (θ : Ω → Fin n → ℝ) (inclusive : Bool) (γ : ℝ)
    (i : Fin n) : ℝ := μ.real {ω | isAbove inclusive γ (percentileRank (θ ω) i)}

/-- Average of the indicators that the reported and true percentile ranks fall on different
sides of the cutoff. The report assigns each rank position exactly once, and both sides use
the same cutoff convention. The average is zero for the empty ensemble. -/
def rankClassificationLoss (inclusive : Bool) (γ : ℝ) (x : Fin n → ℝ)
    (r : Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact mean (fun i ↦
    if isAbove inclusive γ (percentileRank x i) ↔ isAbove inclusive γ (positionPercentile (r i))
      then 0 else 1)

/-- The posterior integral of the rank misclassification loss over the true ensemble. -/
def rankClassificationRisk (μ : Measure Ω) (θ : Ω → Fin n → ℝ) (inclusive : Bool) (γ : ℝ)
    (r : Equiv.Perm (Fin n)) : ℝ :=
  ∫ ω, rankClassificationLoss inclusive γ (θ ω) r ∂μ

/-- Sorting the posterior probabilities that true percentile ranks meet the cutoff minimizes
posterior expected rank misclassification among rank permutations. Every sorted assignment
minimizes, allowing any ordering at tied probabilities, and a sorted assignment exists.

Lin et al., *Loss Function Based Ranking in Two-Stage, Hierarchical Models*, §4, §5.1
Theorem 1 and Appendix B (https://doi.org/10.1214/06-BA130), use an off-grid cutoff, so strict
and inclusive comparisons coincide. Ginestet, arXiv:1105.5004v6, §4.2.2, Eqs. (4.12)–(4.15),
mixes these comparisons. Neither source proves the on-grid variants here: the statement
extends the sorting rule to the grid with one consistent cutoff in both loss and score, using
`Pᵢ ≥ γ` for the inclusive version or `Pᵢ > γ` for the strict version. The hypothesis `_hγ`
retains Lin's range `0 < γ < 1`; the sorting comparison does not use this restriction.
The empty ensemble has one empty rank assignment and zero loss. -/
public theorem_wanted rankClassificationRisk_optimal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : Ω → Fin n → ℝ) (hθ : ∀ i, AEMeasurable (fun ω ↦ θ ω i) μ)
    (inclusive : Bool) (γ : ℝ) (_hγ : γ ∈ Ioo (0 : ℝ) 1) :
    let q := rankExceedance μ θ inclusive γ
    let ordered := fun r : Equiv.Perm (Fin n) ↦ ∀ i j, q i < q j → r i < r j
    (∃ r, ordered r) ∧
      ∀ r, ordered r → IsMinOn (rankClassificationRisk μ θ inclusive γ) univ r

end

end ProbabilityTheory.PosteriorEnsemble
