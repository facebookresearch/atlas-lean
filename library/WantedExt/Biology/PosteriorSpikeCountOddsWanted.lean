/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.PoissonSpikeCountEncoding

@[expose] public section

namespace WantedExt.Biology.PosteriorSpikeCountOddsWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Posterior odds from population spike counts.** For a finite, possibly empty channel type,
let `a i > 0` and `b i > 0` be expected counts under two candidate stimuli, represented by
`true` and `false`, with positive prior weights `pA` and `pB`. Under each stimulus-specific
probability law `P s`, the counts `N s i` have the specified Poisson laws and are independent.
For any natural-number count vector `n`, including zero counts, let
`L s = (P s).real {ω | ∀ i, N s i ω = n i}` and `Z = pA * L true + pB * L false`.
The weights normalized within this candidate pair are `posteriorA = pA * L true / Z` and
`posteriorB = pB * L false / Z`; their log odds equal
`log (pA / pB) + ∑ i, (n i * log (a i / b i) - (a i - b i))`.

The candidates need not be exhaustive, and the prior weights need not sum to one. The pair
normalization gives the posterior odds, while the individual normalized weights need not be
full-model posterior probabilities. The likelihoods use the model of
`poisson_spike_count_likelihood` at unit exposure.

Sources: W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge
University Press, 2014), §11.3, Eqs. (11.13)–(11.14),
https://neuronaldynamics.epfl.ch/online/Ch11.S3.html, specialized to the Poisson likelihood
of §10.2.1, https://neuronaldynamics.epfl.ch/online/Ch10.S2.html. -/
public theorem_wanted poisson_spike_count_log_posterior_odds
    (ι : Type*) [Fintype ι] (Ω : Type*) [MeasurableSpace Ω]
    (P : Bool → Measure Ω) [∀ s, IsProbabilityMeasure (P s)]
    (a b : ι → ℝ≥0) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (N : Bool → ι → Ω → ℕ)
    (hPoisson : ∀ s i,
      HasLaw (N s i) (poissonMeasure (if s then a i else b i)) (P s))
    (hIndependent : ∀ s, iIndepFun (N s) (P s))
    (pA pB : ℝ) (hpA : 0 < pA) (hpB : 0 < pB)
    (n : ι → ℕ) :
    let L : Bool → ℝ := fun s => (P s).real {ω | ∀ i, N s i ω = n i}
    let Z := pA * L true + pB * L false
    let posteriorA := pA * L true / Z
    let posteriorB := pB * L false / Z
    Real.log (posteriorA / posteriorB) = Real.log (pA / pB) +
      ∑ i, ((n i : ℝ) * Real.log ((a i : ℝ) / (b i : ℝ)) -
        ((a i : ℝ) - (b i : ℝ)))

end WantedExt.Biology.PosteriorSpikeCountOddsWanted
