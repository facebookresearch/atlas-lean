/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Statistics.PoissonLikelihood

/-!
# Poisson spike-count encoding

Independent Poisson counts under each stimulus-specific response law have a joint likelihood
that factors over the finite set of recording channels or bins. Exposures and rates are nonnegative;
observed counts may be zero, and the index type may be empty.

## Main results

* `WantedExt.Biology.PoissonSpikeCountEncodingWanted.poisson_spike_count_likelihood`
  transports the count tuple's product-Poisson law to its singleton probability and evaluates
  the likelihood.

Sources: W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge
University Press, 2014), §10.2.1, Eqs. (10.21)–(10.23),
https://neuronaldynamics.epfl.ch/online/Ch10.S2.html; §11.3.1, Fig. 11.10,
https://neuronaldynamics.epfl.ch/online/Ch11.S3.html.
-/

@[expose] public section

namespace WantedExt.Biology.PoissonSpikeCountEncodingWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.PoissonLikelihood
open scoped NNReal

/-- **Poisson spike-count encoding.** For finitely many bins or recording channels, let `Δ i ≥ 0`
be the exposure in seconds and `r s i ≥ 0` the average rate under stimulus `s`. Under the response
law `P s`, assume the natural-number counts `N s i` are independent and have Poisson laws with
means `Δ i * r s i`. Then the probability of every count vector `n` is
`∏ i, poissonLik (Δ i * r s i) (n i)`, where `poissonLik m n = exp (-m) * m ^ n / n!`.

The family `P` specifies response laws given each stimulus; independence is assumed separately
under each `P s`. For bins of one neuron this excludes spike-history effects, and for simultaneous
channels it is an additional conditional-independence assumption. When every mean `Δ i * r s i` is
strictly positive, the likelihood is positive and log scores are finite for every count vector; at
mean `0` the factor `poissonLik 0 k` is `1` for `k = 0` and `0` for `k > 0`. No nonemptiness of
the finite index type is required.

Sources: W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge
University Press, 2014), §10.2.1, Eqs. (10.21)–(10.23),
https://neuronaldynamics.epfl.ch/online/Ch10.S2.html; §11.3.1, Fig. 11.10,
https://neuronaldynamics.epfl.ch/online/Ch11.S3.html.
The finite-channel formula, including zero means, is derived here from the independent Poisson
laws. -/
public theorem poisson_spike_count_likelihood
    (S : Type*) (ι : Type*) [Fintype ι] (Ω : Type*) [MeasurableSpace Ω]
    (P : S → Measure Ω) [∀ s, IsProbabilityMeasure (P s)]
    (Δ : ι → ℝ≥0) (r : S → ι → ℝ≥0)
    (N : S → ι → Ω → ℕ)
    (hPoisson : ∀ s i, HasLaw (N s i) (poissonMeasure (Δ i * r s i)) (P s))
    (hIndependent : ∀ s, iIndepFun (N s) (P s)) :
    ∀ (s : S) (n : ι → ℕ),
      (P s).real {ω | ∀ i, N s i ω = n i} =
        ∏ i, poissonLik ((Δ i : ℝ) * (r s i : ℝ)) (n i) := by
  intro s n
  have hLaw := (hIndependent s).hasLaw_pi (hPoisson s)
  calc
    (P s).real {ω | ∀ i, N s i ω = n i} =
        (Measure.pi fun i => poissonMeasure (Δ i * r s i)).real {n} := by
      simpa only [← funext_iff, Set.ofPred_eq_eq_singleton] using
        hLaw.measureReal_eq (p := fun x => x = n) (measurableSet_singleton n)
    _ = _ := by
      simpa only [NNReal.coe_mul, poissonLik] using
        pi_poissonMeasure_real_singleton (fun i => Δ i * r s i) n

end WantedExt.Biology.PoissonSpikeCountEncodingWanted
