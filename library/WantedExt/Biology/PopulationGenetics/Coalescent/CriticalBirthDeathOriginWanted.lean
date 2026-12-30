/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.CriticalBirthDeathSample

/-!
# Posterior origin of a sampled critical birth–death tree

The joint law of the rescaled origin and the consecutive sample depths under a power prior.

## References

* As stated on the repository page *Posterior law of a critical branching time of origin*,
  `posterior-law-of-critical-branching-origin.md` in
  `sample-genealogies-of-critical-birth-death-processes` under
  `graph/roadmap/Biology/coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator`,
  which credits [G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns
  for critical branching populations* (Proposition 2.6)][achaz2014sample] (not read; unverified).
-/

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Biology.CriticalBirthDeathSampleWanted

/-- For `0 < p < N` and natural numbers `0 ≤ i < n`, give the rescaled origin `t > 0` the
possibly improper prior density `t⁻ⁱ` (uniform for `i = 0`, log-uniform for `i = 1`). In a
critical tree with birth and death rates one observed after time `N * t`, retain each extant
leaf independently with probability `p / N`. Weight the prior by the probability of retaining
exactly `n` leaves. This gives a positive finite normalizing constant.

The resulting joint probability law of the origin and the ordered consecutive divergence depths
divided by `N` has origin density `p * n * choose (n - 1) i * (p*t)^(n-i-1) / (1+p*t)^(n+1)`
on the positive half-line and zero elsewhere. For Borel sets of depths `A` and origins `B`,
the joint probability is the integral over `B` of the fixed-origin conditional probability of
`A` against this density. Taking all origins gives the genealogy mixture. For `n = 1`, only
`i = 0` is allowed and the depth vector is empty.

Source: as stated on the repository page *Posterior law of a critical branching time of origin*,
`posterior-law-of-critical-branching-origin.md` in
`sample-genealogies-of-critical-birth-death-processes` under
`graph/roadmap/Biology/coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator`,
which credits [G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns
for critical branching populations* (Proposition 2.6)][achaz2014sample] (not read; unverified). -/
theorem_wanted posterior_origin_law (N p : ℝ) (n i : ℕ) (hp : 0 < p) (hpN : p < N) (hi : i < n) :
    let dt := volume.restrict (Set.Ioi (0 : ℝ))
    let w := fun t : ℝ =>
      noiseLaw {u | sampleCount (genealogy 1 (p / N) (N * t) u) = n} * ENNReal.ofReal ((t ^ i)⁻¹)
    let Z := ∫⁻ t, w t ∂dt
    let h := fun t : ℝ => ENNReal.ofReal
      (p * n * (n - 1).choose i * (p * t) ^ (n - i - 1) / (1 + p * t) ^ (n + 1))
    let P := fun t : ℝ => (conditionedLaw 1 (p / N) (N * t) n).map
      (nodeDepths 1 (p / N) (N * t) N n)
    0 < Z ∧ Z < ∞ ∧
      ∃ μ : Measure (ℝ × (Fin (n - 1) → ℝ)), IsProbabilityMeasure μ ∧
        μ.map Prod.fst = dt.withDensity h ∧
        ∀ A : Set (Fin (n - 1) → ℝ), MeasurableSet A → ∀ B : Set ℝ, MeasurableSet B →
          μ (B ×ˢ A) = (∫⁻ t in B, P t A * w t ∂dt) / Z ∧
          μ (B ×ˢ A) = ∫⁻ t in B, P t A * h t ∂dt

end WantedExt.Biology.CriticalBirthDeathSampleWanted
