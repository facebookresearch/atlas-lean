/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ConsecutiveSeeding
public import MathlibExt.Probability.Distributions.DirichletMultinomial
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Dirichlet clone frequencies and polyclonality of metastases

In the consecutive-seeding model of `Domains.Biology.CancerGenomics.ConsecutiveSeeding`, the
sizes `Y_1, …, Y_N` at a time `t > 0` of the clones of a metastasis are independent negative
binomial variables with shapes `k_i = λ_i / b` and a common success probability
(`negBinomial_cloneSizes`). Heyde, Reiter, Naxerova and Nowak (2019, Eqs. [3]–[6]) describe the
clone sizes given the total size `Y = ∑ Y_i` of the metastasis: their Dirichlet-multinomial law,
the mean number of clones present, the probability that the metastasis is polyclonal, and the
Dirichlet law of the clone frequencies `Y_i / Y` of a large metastasis.

* `dirichletMultinomial_cloneSizes`: all these claims, for a metastasis examined when its total
  size is `Y`, that is, under the conditional law given `∑ Y_i = Y`.

## References

* A. Heyde, J. G. Reiter, K. Naxerova and M. A. Nowak, *Consecutive seeding and transfer of
  genetic diversity in metastasis*, Proc. Natl. Acad. Sci. USA 116 (2019), 14129–14137,
  Results, Eqs. [3]–[6], and SI Appendix.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology NNReal BoundedContinuousFunction

namespace WantedExt.Biology.CancerGenomics.ConsecutiveSeedingWanted

open Domains.Biology.CancerGenomics.ConsecutiveSeeding

/-- **Dirichlet clone frequencies and polyclonality of metastases** (Heyde, Reiter, Naxerova and
Nowak 2019, Eqs. [3]–[6]).

Take the consecutive-seeding model of `negBinomial_cloneSizes` with `N = m + 1` clones: cells of
clone `i` arrive at a metastatic site as a Poisson process of rate `lam i > 0`, each arriving cell
founds a lineage with division rate `b` and death rate `d`, `b > d > 0` (`IsClonalSeeding`, with
interarrival times `T i` and lineage sizes `X i`), and the clones' data are independent. Write
`k_i = lam i / b` for the influxes and `k = ∑ k_i`. Fix a time `t > 0`, let `Y_i` be the size of
clone `i` at time `t` (`cloneSize`), and let the metastasis be examined when its total size is
`Y = ∑ Y_i`: probabilities and means below are taken under the conditional law `P[|∑ Y_i = Y]`.
Let `n` be the number of clones present (`Y_i > 0`). The generalized binomial coefficients
`C(a + m - 1, m) = a (a + 1) ⋯ (a + m - 1) / m!` are `Ring.choose (a + m - 1) m`; for `a > 0` they
equal `Γ(a + m) / (Γ(a) m!)`. Then:

* **Clone sizes.** For every `Y` and all clone sizes `y_i` with `∑ y_i = Y`,
  `P(Y_1 = y_1, …, Y_N = y_N) = ∏_i C(y_i + k_i - 1, y_i) / C(Y + k - 1, Y)`, and this is the
  Dirichlet-multinomial mass `dirichletMultinomialReal Y k y` (the law of the colour counts of the
  Pólya urn with initial weights `k_i`, `map_counts_blackwellMacQueen`).
* **Number of clones.** For every `Y`, the mean of `n` is
  `N - ∑_i C(Y + k - k_i - 1, Y) / C(Y + k - 1, Y)`; for every `Y ≥ 1`, the probability that the
  metastasis is polyclonal is `P(n > 1) = 1 - ∑_i C(Y + k_i - 1, Y) / C(Y + k - 1, Y)`.
* **Clone frequencies.** As `Y → ∞`, the clone frequencies `γ_i = Y_i / Y` converge in law to the
  Dirichlet law `Dir(k)` (`dirichletMeasure`), with density `Γ(k) ∏_i γ_i^{k_i - 1} / Γ(k_i)` on
  the simplex: `E f(γ) → ∫ f dDir(k)` for every bounded continuous `f`. Under `Dir(k)`, the mean of
  `γ_i` is `γ̄_i = k_i / k`; with at least two clones, `γ_i` has the Beta law
  `Beta(k γ̄_i, k (1 - γ̄_i))` (`betaMeasure`); and `Var(γ_i) = γ̄_i (1 - γ̄_i) / (1 + k)`.

The source's approximation `P(n > 1) ≈ 1 - Γ(κ + 1) Y^{-κ}` for equal small influxes
(`k ≪ N`, `κ = k (1 - 1 / N)`), and the threshold `κ < 1 / log₂ Y` for monoclonality read from
it, are approximations and are not stated here. -/
public theorem_wanted dirichletMultinomial_cloneSizes {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ} {lam : Fin (m + 1) → ℝ≥0} {b d : ℝ}
    {T : Fin (m + 1) → ℕ → Ω → ℝ} {X : Fin (m + 1) → ℝ≥0 → ℕ → Ω → ℕ} (hd : 0 < d)
    (hdb : d < b) (hlam : ∀ i, 0 < lam i) (h : ∀ i, IsClonalSeeding P (lam i) b d (T i) (X i))
    (hind : iIndepFun (fun i ω ↦ ((fun n ↦ T i n ω), fun s j ↦ X i s j ω)) P) {t : ℝ≥0}
    (ht : 0 < t) :
    let N : ℝ := m + 1
    let k : Fin (m + 1) → ℝ := fun i ↦ lam i / b
    let K : ℝ := ∑ i, k i
    let Y : Fin (m + 1) → Ω → ℕ := fun i ↦ cloneSize (T i) (X i) t
    let given : ℕ → Measure Ω := fun n ↦ P[|{ω | ∑ i, Y i ω = n}]
    let clones : Ω → ℕ := fun ω ↦ (Finset.univ.filter fun i ↦ 0 < Y i ω).card
    -- clone sizes: the Dirichlet-multinomial law given the total
    (∀ (n : ℕ) (y : Fin (m + 1) → ℕ), ∑ i, y i = n →
      (given n).real {ω | ∀ i, Y i ω = y i} =
          (∏ i, Ring.choose ((y i : ℝ) + k i - 1) (y i)) / Ring.choose ((n : ℝ) + K - 1) n ∧
        (given n).real {ω | ∀ i, Y i ω = y i} = dirichletMultinomialReal n k y) ∧
    -- the mean number of clones present
    (∀ n : ℕ, ∫ ω, (clones ω : ℝ) ∂given n =
      N - ∑ i, Ring.choose ((n : ℝ) + K - k i - 1) n / Ring.choose ((n : ℝ) + K - 1) n) ∧
    -- the probability of polyclonality
    (∀ n : ℕ, 1 ≤ n → (given n).real {ω | 1 < clones ω} =
      1 - ∑ i, Ring.choose ((n : ℝ) + k i - 1) n / Ring.choose ((n : ℝ) + K - 1) n) ∧
    -- clone frequencies: the Dirichlet limit
    (∀ f : (Fin (m + 1) → ℝ) →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦ ∫ ω, f (fun i ↦ (Y i ω : ℝ) / n) ∂given n) atTop
        (𝓝 (∫ γ, f γ ∂dirichletMeasure k))) ∧
    -- the means, Beta marginals and variances of the limit frequencies
    (∀ i, ∫ γ, γ i ∂dirichletMeasure k = k i / K) ∧
    (0 < m → ∀ i, (dirichletMeasure k).map (fun γ ↦ γ i) =
      betaMeasure (K * (k i / K)) (K * (1 - k i / K))) ∧
    (∀ i, variance (fun γ ↦ γ i) (dirichletMeasure k) = k i / K * (1 - k i / K) / (1 + K))

end WantedExt.Biology.CancerGenomics.ConsecutiveSeedingWanted
