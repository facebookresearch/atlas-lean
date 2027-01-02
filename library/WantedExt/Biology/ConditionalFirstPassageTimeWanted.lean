/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Basic

/-! # Conditional first passage times under exponential inactivation

## Remarks

The source's claims beyond the statement above. A signaling molecule is activated at the
cell membrane and diffuses through the cytosol, with reflecting cell membrane and organelle
surfaces and an absorbing nuclear membrane. Its active density satisfies
`∂ₜ pλ = D Δpλ - λ pλ`, with zero density on the nuclear membrane and zero normal flux on
reflecting surfaces, so `pλ(t) = exp (-λ * t) * p₀(t)` and the arrival density is
`exp (-λ * t) * f(t)` (Results, "Signal inactivation", Equations 7–9). Holding the expected
number of arrivals fixed by activating a number of molecules proportional to `1 / Zλ` moves
the conditional arrival distribution earlier as the inactivation rate grows. The source also
reports a sharper signal in this model (Equations 13–14); this does not follow from stochastic
order alone. The source also considers the voxel model on
reconstructed cell geometries (Equations 10–12). Source:
https://doi.org/10.1371/journal.pcbi.1008356.
-/

@[expose] public section

namespace WantedExt.Biology.ConditionalFirstPassageTimeWanted

open MeasureTheory ProbabilityTheory Set

/-- **First-passage density on positive times.** The measure with density
`ENNReal.ofReal (f t)` with respect to Lebesgue measure restricted to `(0, ∞)`. -/
noncomputable def firstPassageLaw (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f t))

/-- **Arrival probability under exponential inactivation.** The integral
`∫ t, Real.exp (-rate * t) ∂firstPassageLaw f`. -/
noncomputable def arrivalProbability (f : ℝ → ℝ) (rate : ℝ) : ℝ :=
  mgf id (firstPassageLaw f) (-rate)

/-- **Exponentially tilted conditional arrival law.** The measure `firstPassageLaw f`
tilted by `Real.exp (-rate * t)` and normalized by its integral against that measure:
its density relative to `firstPassageLaw f` is
`ENNReal.ofReal (Real.exp (-rate * t) / arrivalProbability f rate)`. -/
noncomputable def conditionalArrivalLaw (f : ℝ → ℝ) (rate : ℝ) : Measure ℝ :=
  (firstPassageLaw f).tilted (fun t ↦ -rate * t)

/-- **Conditional mean arrival time.** The integral of time against the conditional
arrival law, `∫ t, t ∂conditionalArrivalLaw f rate`. -/
noncomputable def conditionalMean (f : ℝ → ℝ) (rate : ℝ) : ℝ :=
  ∫ t, t ∂conditionalArrivalLaw f rate

/-- **Conditional first-passage times decrease with inactivation.**
Let `f : ℝ → ℝ` be measurable, strictly positive at every positive time, integrable on
`(0, ∞)`, with integral one there and integrable first moment `t * f t` there.
For every nonnegative inactivation rate `λ`, the arrival probability `Zλ` is positive
and equals `∫ t in Ioi 0, Real.exp (-λ * t) * f t`. The conditional arrival law is a
probability measure, and at every `t > 0` its CDF equals
`(∫ s in Ioo 0 t, Real.exp (-λ * s) * f s) / Zλ`.

On nonnegative rates, `Zλ` is strictly decreasing, and the conditional CDF at every
fixed positive time is strictly increasing. The conditional law has finite mean, and
the derivative of `log Zλ` within the nonnegative rates is minus that mean, including
the right derivative at zero. The conditional mean is strictly decreasing. At every
nonnegative rate there is a unique positive time with conditional CDF equal to `1 / 2`,
and these conditional medians are strictly decreasing in the rate.

Source: J. Ma, M. Do, M. A. Le Gros, C. S. Peskin, C. A. Larabell, Y. Mori, and
S. A. Isaacson, "Strong intracellular signal inactivation produces sharper and more robust
signaling from cell membrane to nucleus", PLoS Computational Biology 16(11) (2020),
e1008356, Results "Signal inactivation", Equations 7–12, Theorem 1 and Corollary 1,
S1 Text, Section SI1, https://doi.org/10.1371/journal.pcbi.1008356. -/
public theorem_wanted conditionalFirstPassageTime_decreases_with_inactivation
    (f : ℝ → ℝ) (hf : Measurable f)
    (hpos : ∀ t : ℝ, 0 < t → 0 < f t)
    (hint : IntegrableOn f (Ioi 0))
    (hmass : (∫ t in Ioi 0, f t) = 1)
    (hmean : IntegrableOn (fun t ↦ t * f t) (Ioi 0)) :
    (∀ rate ∈ Ici (0 : ℝ),
      0 < arrivalProbability f rate ∧
      IsProbabilityMeasure (conditionalArrivalLaw f rate) ∧
      arrivalProbability f rate = (∫ t in Ioi 0, Real.exp (-rate * t) * f t) ∧
      ∀ t : ℝ, 0 < t →
        cdf (conditionalArrivalLaw f rate) t =
          (∫ s in Ioo 0 t, Real.exp (-rate * s) * f s) / arrivalProbability f rate) ∧
    StrictAntiOn (arrivalProbability f) (Ici 0) ∧
    (∀ t : ℝ, 0 < t →
      StrictMonoOn (fun rate ↦ cdf (conditionalArrivalLaw f rate) t) (Ici 0)) ∧
    (∀ rate ∈ Ici (0 : ℝ),
      Integrable id (conditionalArrivalLaw f rate) ∧
      HasDerivWithinAt (fun r ↦ Real.log (arrivalProbability f r))
        (-conditionalMean f rate) (Ici 0) rate) ∧
    StrictAntiOn (conditionalMean f) (Ici 0) ∧
    ∃ median : ℝ → ℝ,
      (∀ rate ∈ Ici (0 : ℝ),
        0 < median rate ∧
        ∀ t : ℝ, cdf (conditionalArrivalLaw f rate) t = (1 / 2 : ℝ) ↔ t = median rate) ∧
      StrictAntiOn median (Ici 0)

end WantedExt.Biology.ConditionalFirstPassageTimeWanted
