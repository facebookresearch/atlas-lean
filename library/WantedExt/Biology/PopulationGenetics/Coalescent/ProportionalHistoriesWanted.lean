/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import MathlibExt.Probability.Distributions.SaturatedGammaMixture

/-!
# Distinguishing proportional population histories from pairwise coalescence times

The two formulas concern the same equal-prior decision rule, first for a single pair and
then for a pair at each of several independent loci. The observation laws are on the original
time scale, not on a scale on which the waiting times are assumed to be exponential.
-/

public section

open MeasureTheory
open Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange
open MathlibExt.InformationTheory.MeasurePinsker (testError)
open ProbabilityTheory.SaturatedGammaMixture (lowerGamma)

namespace WantedExt.Biology.PopulationGenetics.Coalescent

/-- **Bayes accuracy for proportional population histories.** Let `N` be positive at nonnegative
ages and `0 < c < 1`. Under histories `N` and `c N` respectively, the finite pairwise coalescence
time has probability law `P` or `Q`: for history `M`, its survival at `t ≥ 0` is
`exp (−∫₀ᵗ 1/M(s) ds)` with locally integrable inverse size. The laws on the real line exclude
a positive probability of never coalescing.

At `k` independent loci let `p` and `q` be the two product laws. Under equal prior odds the
posterior probabilities are their densities relative to `p + q`. Choose the smaller population
history on `chooseQ`, including ties, and the other history elsewhere. The probability of a
correct choice is `(c^(c/(1−c)) + 1 − c^(1/(1−c)))/2` for one locus. For any positive number
`J` of loci it is `(1 − γ(J, c u)/Γ(J) + γ(J, u)/Γ(J))/2`, with `u = J log(1/c)/(1−c)` and
`γ` the lower incomplete gamma integral. Both expressions are independent of `N`.

Source: J. E. Johndrow and J. A. Palacios, *Exact limits of inference in coalescent models*,
Theoretical Population Biology (2019), PMCID PMC6541399, §6, Theorems 6.1 and 6.2,
equation (6.2) (not read; unverified). -/
theorem_wanted proportionalHistories_bayesAccuracy (N : ℝ → ℝ) (hN : ∀ t, 0 ≤ t → 0 < N t)
    (c : ℝ) (hc : 0 < c) (hc' : c < 1) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsPairTimeLaw N P) (hQ : IsPairTimeLaw (fun t => c * N t) Q) :
    let correct := fun k : ℕ =>
      let p := sampleLaw P k
      let q := sampleLaw Q k
      let chooseQ := {x | p.rnDeriv (p + q) x ≤ q.rnDeriv (p + q) x}
      1 - testError p q chooseQ
    correct 1 = c ^ (c / (1 - c)) / 2 + (1 - c ^ (1 / (1 - c))) / 2 ∧
      ∀ J : ℕ, 0 < J →
        correct J = (1 - lowerGamma J (J * c * Real.log (1 / c) / (1 - c)) / Real.Gamma J +
          lowerGamma J (J * Real.log (1 / c) / (1 - c)) / Real.Gamma J) / 2

end WantedExt.Biology.PopulationGenetics.Coalescent
