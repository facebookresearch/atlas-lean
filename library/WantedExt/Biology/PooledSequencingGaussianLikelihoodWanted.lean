/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.PooledSequencingGaussianLikelihood

/-! # Gaussian approximation to pooled-sequencing time-series likelihoods -/

@[expose] public section

namespace WantedExt.Biology.PooledSequencingGaussianLikelihoodWanted

open Domains.Biology.PopulationGenetics.PooledSequencingGaussianLikelihood
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped BigOperators Topology

/-- The parameters with `0 < N`, `0 < 1 + s`, `0 < 1 + h s`, every `r_k ∈ [0, 1/2]`, and `G₀ h =
counts h / (2N)` for some haplotype counts `counts` with total `2N`, where `N`, `s`, `h` and
`r_k` are `θ.effectiveSize`, `θ.selection`, `θ.dominance` and `θ.recombination k`. -/
def admissibleParameters {L : ℕ} (G₀ : Founders L) : Set (Parameters L) :=
  {θ | 0 < θ.effectiveSize ∧ 0 < 1 + θ.selection ∧
    0 < 1 + θ.dominance * θ.selection ∧
    (∀ j, θ.recombination j ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
    ∃ counts : Haplotype L → ℕ, (∑ h, counts h = 2 * θ.effectiveSize) ∧
      ∀ h, G₀ h = (counts h : ℝ) / (2 * (θ.effectiveSize : ℝ))}
/-- If `K` is positive definite, then:
- `multivariateGaussian m K` has Lebesgue density `densityFromMoments m K`;
- `likelihoodFromMoments m K c D` is the integral over the cube of `binomialWeight c D` times
  that density;
- for positive coverages `C n` tending to infinity in every coordinate, and counts `E n ≤ C n`
  whose frequencies `E n / C n` converge to a point `q` of the cube, `coverageScale (C n) *
  likelihoodFromMoments m K (C n) (E n)` tends to `densityFromMoments m K q`, and its ratio to the
  density at `E n / C n` tends to `1`. -/
def GaussianLikelihoodProperties {T L R : ℕ} (m : Vector T L R)
    (K : Matrix (Coordinate T L R) (Coordinate T L R) ℝ)
    (c D : Coordinate T L R → ℕ) : Prop :=
  K.PosDef →
    multivariateGaussian m K =
      volume.withDensity (fun x => ENNReal.ofReal (densityFromMoments m K x)) ∧
    likelihoodFromMoments m K c D =
      (∫ x in cube T L R, binomialWeight c D x * densityFromMoments m K x) ∧
    (∀ (C E : ℕ → Coordinate T L R → ℕ) (q : Vector T L R),
      (∀ n a, 0 < C n a) → (∀ n a, E n a ≤ C n a) →
      (∀ a, Tendsto (fun n => C n a) atTop atTop) → q ∈ cube T L R →
      Tendsto (fun n => observedFrequencies (C n) (E n)) atTop (𝓝 q) →
      Tendsto (fun n => coverageScale (C n) * likelihoodFromMoments m K (C n) (E n))
        atTop (𝓝 (densityFromMoments m K q)) ∧
      Tendsto (fun n => coverageScale (C n) * likelihoodFromMoments m K (C n) (E n) /
        densityFromMoments m K (observedFrequencies (C n) (E n))) atTop (𝓝 1))
/-- Probability laws on the frequency cube whose supplied covariance is positive semidefinite. -/
def ValidMomentSources {T L : ℕ} (t : Fin T → ℕ)
    (one : ℕ → Fin L → Measure ℝ)
    (two : ℕ → ℕ → Fin L → Fin L → Measure (ℝ × ℝ)) : Prop :=
  (∀ a : Site T L, IsProbabilityMeasure (one (t a.1) a.2) ∧
    one (t a.1) a.2 (Set.Icc (0 : ℝ) 1) = 1) ∧
  (∀ a b : Site T L, IsProbabilityMeasure (two (t a.1) (t b.1) a.2 b.2) ∧
    two (t a.1) (t b.1) a.2 b.2 (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1) ∧
  Matrix.PosSemidef (sourceCovariance t one two)
/-- `θ` lies in `A` and maximizes `ℓ` on `A`. -/
def IsLikelihoodEstimate {Θ : Type*} (ℓ : Θ → ℝ) (A : Set Θ) (θ : Θ) : Prop :=
  θ ∈ A ∧ IsMaxOn ℓ A θ
/-- Two properties of `ℓ` on subsets of `admissible`:
- `θ` is a likelihood estimate on `A` exactly when `θ ∈ A` and `ℓ ζ ≤ ℓ θ` for every `ζ ∈ A`;
- for nested sets `A₀ ⊆ A₁` with likelihood estimates `θ₀`, `θ₁` of positive likelihood,
  `likelihoodRatioStatistic ℓ θ₀ θ₁ = 2 (log ℓ θ₁ - log ℓ θ₀)`, and it is nonnegative. -/
def LikelihoodInference {Θ : Type*} (ℓ : Θ → ℝ) (admissible : Set Θ) : Prop :=
  (∀ (A : Set Θ) (θ : Θ), A ⊆ admissible →
    (IsLikelihoodEstimate ℓ A θ ↔ θ ∈ A ∧ ∀ ζ ∈ A, ℓ ζ ≤ ℓ θ)) ∧
  (∀ (A₀ A₁ : Set Θ) (θ₀ θ₁ : Θ), A₀ ⊆ A₁ → A₁ ⊆ admissible →
    IsLikelihoodEstimate ℓ A₀ θ₀ → IsLikelihoodEstimate ℓ A₁ θ₁ →
    0 < ℓ θ₀ → 0 < ℓ θ₁ →
    likelihoodRatioStatistic ℓ θ₀ θ₁ = 2 * (Real.log (ℓ θ₁) - Real.log (ℓ θ₀)) ∧
    0 ≤ likelihoodRatioStatistic ℓ θ₀ θ₁)

/-- **Pooled-sequencing likelihood and its Gaussian approximation.**
The latent law is the founder-initialized multi-locus diploid Wright–Fisher chain:
random mating, relative fitnesses `1`, `1 + hs`, `1 + s` at `candidate`, with dominance
`h` and selection coefficient `s`, meiosis with independent adjacent-interval switches, and
multinomial sampling of `2N` gametes.
Founders are nonnegative normalized frequencies of an integer configuration of `2N`
gametes. Positive fitnesses allow overdominance (`h > 1`). Recombination is indexed by
the `L - 1` adjacent intervals, with rates in `[0, 1/2]`; the pairwise fraction is
`(1 - ∏(1 - 2r)) / 2` over the intervening intervals. This no-interference convention is
the formalization's choice: the source gives recombination fractions only within its two-
and three-locus models. Sampling generations are strictly increasing. There is at least one
sampling generation, locus and replicate, and every read count is at most its coverage.

In the neutral case, one-site marginals are the canonical `wrightFisher (2N)` laws,
and two-site, two-time marginals are projections of the canonical haplotype
`twoGenerationLaw`. These are conclusions, including coincident loci, both time
orders, and temporal covariances. Their integrals determine the exact mean and
covariance; no low-dimensional marginal identity is assumed. The drift-corrected
expansion of these moments has a remainder and is not asserted to be exact here.
For selection, the source uses approximate low-dimensional calculations. The
selected clause takes supplied one- and two-locus probability laws supported on the
frequency cube, a positive semidefinite moment matrix, and explicit moment-error
bounds; its Gaussian reproduces those supplied moments within the assumed errors
of the full Wright–Fisher moments. No selected marginal equality or error rate is
claimed. Both this selected approximation and the ideal Gaussian, which uses the
exact full-law moments for every parameter, define likelihoods with the density,
deep-coverage, and conditional inference properties below.

Sequencing is independently binomial conditional on the latent path. The exact
likelihood is a measure integral, allowing discrete finite-population laws; its
Lebesgue-density form is conditional on such a representation. The unrestricted
Gaussian matches the exact first two moments, retaining linkage and temporal
covariance and iid replicate blocks.
Only the likelihood integral is restricted to the cube, without renormalization
or a claim that restriction preserves moments. Singular covariance is allowed;
an ordinary density and the deep-coverage clauses require positive definiteness.

For valid positive coverages growing in every coordinate and frequencies converging
in the cube, the likelihood multiplied by `∏(c + 1)` converges to the Gaussian
density, and its ratio to that density at `D/c` converges to one. The proportionality
factor is independent of parameters. Estimates and nested likelihood-ratio
statistics use admissible parameter sets and are conditional on fitted maxima
and positive likelihoods. Selected approximation families have valid moment
sources at every admissible parameter. No existence,
consistency, or reference-distribution guarantee is asserted.

Source: J. Terhorst, C. Schlötterer and Y. S. Song, "Multi-locus analysis of genomic
time series data from experimental evolution", PLoS Genetics 11 (2015), e1005069,
https://doi.org/10.1371/journal.pgen.1005069, equations (1)–(4), (10), and Methods.
The normalized binomial-kernel limit specifies the deep-coverage approximation. -/
theorem_wanted pooledSequencingGaussianLikelihood (T L R : ℕ)
    (hT : 0 < T) (hL : 0 < L) (hR : 0 < R)
    (t : Fin T → ℕ) (ht : StrictMono t) (candidate : Fin L)
    (G₀ : Founders L) (hG₀ : ∀ h, 0 ≤ G₀ h) (hG₁ : ∑ h, G₀ h = 1)
    (θ : Parameters L) (hN : 0 < θ.effectiveSize)
    (hFitness₁ : 0 < 1 + θ.selection)
    (hFitnessHet : 0 < 1 + θ.dominance * θ.selection)
    (hr : ∀ j, θ.recombination j ∈ Set.Icc (0 : ℝ) (1 / 2))
    (counts₀ : Haplotype L → ℕ) (hCounts : ∑ h, counts₀ h = 2 * θ.effectiveSize)
    (hFounders : ∀ h, G₀ h = (counts₀ h : ℝ) / (2 * (θ.effectiveSize : ℝ)))
    (c D : Coordinate T L R → ℕ) (hD : ∀ a, D a ≤ c a) :
    let P := wrightFisherPathLaw G₀ θ t candidate
    θ ∈ admissibleParameters G₀ ∧
    (∀ z : Founders L, ValidFrequencies z →
      ValidFrequencies (gameteFrequencies θ candidate z)) ∧
    (∀ p, haplotypeHistoryLaw θ candidate (∑ i, t i) G₀ p ≠ 0 →
      ∀ n, ValidFrequencies (p n)) ∧
    IsProbabilityMeasure P ∧
    (∀ x : Coordinate T L R → unitInterval,
      (samplingLaw c x).real {D} = binomialWeight c D (frequencyVector x)) ∧
    (exactLikelihood R P c D = ∫ x in cube T L R, binomialWeight c D x ∂latentLaw R P) ∧
    (∀ p : Vector T L R → ℝ, Measurable p → (∀ x, 0 ≤ p x) →
      latentLaw R P = (volume.restrict (cube T L R)).withDensity (fun x => ENNReal.ofReal (p x)) →
      exactLikelihood R P c D = ∫ x in cube T L R, binomialWeight c D x * p x) ∧
    (θ.selection = 0 →
      (∀ a : Site T L, P.map (fun x => (x a : ℝ)) =
        neutralOneLocusLaw (2 * θ.effectiveSize) (t a.1)
          (founderAlleleCount (2 * θ.effectiveSize) counts₀ a.2)) ∧
      (∀ a b : Site T L, P.map (fun x => ((x a : ℝ), (x b : ℝ))) =
        neutralPairLaw G₀ θ t a b) ∧
      (∀ a : Site T L, pathMean P a = ∫ y, y ∂
        neutralOneLocusLaw (2 * θ.effectiveSize) (t a.1)
          (founderAlleleCount (2 * θ.effectiveSize) counts₀ a.2)) ∧
      (∀ a b : Site T L, pathCovariance P a b =
        (∫ y, y.1 * y.2 ∂neutralPairLaw G₀ θ t a b) - pathMean P a * pathMean P b)) ∧
    IsGaussian (gaussianLaw R P) ∧
    (gaussianCovariance R P).PosSemidef ∧
    (∫ x, x ∂latentLaw R P) = gaussianMean R P ∧
    (∫ x, x ∂gaussianLaw R P) = gaussianMean R P ∧
    (∀ a b : Coordinate T L R,
      covariance (fun x => x a) (fun x => x b) (latentLaw R P) = gaussianCovariance R P a b ∧
      covariance (fun x => x a) (fun x => x b) (gaussianLaw R P) = gaussianCovariance R P a b) ∧
    (iIndepFun (fun k (x : Vector T L R) => toLp 2 (fun a : Site T L => x (a, k)))
      (latentLaw R P)) ∧
    (iIndepFun (fun k (x : Vector T L R) => toLp 2 (fun a : Site T L => x (a, k)))
      (gaussianLaw R P)) ∧
    (∀ k : Fin R,
      HasLaw (fun x : Vector T L R => toLp 2 (fun a : Site T L => x (a, k)))
        (P.map (fun x => toLp 2 (fun a => (x a : ℝ)))) (latentLaw R P) ∧
      HasLaw (fun x : Vector T L R => toLp 2 (fun a : Site T L => x (a, k)))
        (multivariateGaussian (toLp 2 (pathMean P)) (pathCovariance P)) (gaussianLaw R P)) ∧
    (θ.selection ≠ 0 → ∀
      (one : ℕ → Fin L → Measure ℝ)
      (two : ℕ → ℕ → Fin L → Fin L → Measure (ℝ × ℝ)),
      ValidMomentSources t one two →
      let Q := selectedGaussianLaw R t one two
      IsGaussian Q ∧
      (∀ a : Coordinate T L R, (∫ x, x a ∂Q) = sourceMean t one a.1) ∧
      (∀ a b : Coordinate T L R, covariance (fun x => x a) (fun x => x b) Q =
        if a.2 = b.2 then sourceCovariance t one two a.1 b.1 else 0) ∧
      iIndepFun (fun k (x : Vector T L R) => toLp 2 (fun a : Site T L => x (a, k))) Q ∧
      (∀ k : Fin R,
        HasLaw (fun x : Vector T L R => toLp 2 (fun a : Site T L => x (a, k)))
          (multivariateGaussian (toLp 2 (sourceMean t one)) (sourceCovariance t one two)) Q) ∧
      GaussianLikelihoodProperties (sourceGaussianMean R t one)
        (sourceGaussianCovariance R t one two) c D ∧
      (∀ (meanError : Site T L → ℝ) (covarianceError : Site T L → Site T L → ℝ),
        (∀ a, |pathMean P a - sourceMean t one a| ≤ meanError a) →
        (∀ a b, |pathCovariance P a b - sourceCovariance t one two a b| ≤ covarianceError a b) →
        (∀ a : Coordinate T L R,
          |(∫ x, x a ∂latentLaw R P) - (∫ x, x a ∂Q)| ≤ meanError a.1) ∧
        (∀ a b : Coordinate T L R,
          |covariance (fun x => x a) (fun x => x b) (latentLaw R P) -
            covariance (fun x => x a) (fun x => x b) Q| ≤
              if a.2 = b.2 then covarianceError a.1 b.1 else 0))) ∧
    GaussianLikelihoodProperties (gaussianMean R P) (gaussianCovariance R P) c D ∧
    LikelihoodInference (fun η : Parameters L =>
      gaussianLikelihood R (wrightFisherPathLaw G₀ η t candidate) c D) (admissibleParameters G₀) ∧
    (∀ (one : Parameters L → ℕ → Fin L → Measure ℝ)
      (two : Parameters L → ℕ → ℕ → Fin L → Fin L → Measure (ℝ × ℝ)),
      (∀ η ∈ admissibleParameters G₀, ValidMomentSources t (one η) (two η)) →
      LikelihoodInference (fun η : Parameters L =>
        selectedGaussianLikelihood R t (one η) (two η) c D) (admissibleParameters G₀))

end WantedExt.Biology.PooledSequencingGaussianLikelihoodWanted
