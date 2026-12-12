/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.Probability.BrownianMotionExistence
public import MathlibExt.Probability.RegularConditionalDistribution

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- **Brownian bridge from arbitrary endpoints.** For a real Brownian motion `W`, real
starting point `x` and horizon `T > 0`, the processes
`B y t = x + (t / T) * (y - x) + W t - (t / T) * W T` on `[0, T]` have continuous
paths, are Gaussian, start at `x`, and end at `y`. Their path laws form a weakly continuous
family in `y` and a regular conditional distribution of the path `x + W` given `x + W T`.
Every other weakly continuous probability-law family represented by a regular conditional
distribution for these same maps and measure equals this family at every endpoint. Thus it is
the unique weakly continuous version, including at conditioning values of probability zero.

We use measurable coordinates and an everywhere continuous representative with `W 0 = 0`
pointwise so that the path-valued random variables and exact endpoints are well defined.
Brownian motion is supplied by `exists_isBrownianReal`; continuous representatives are supplied
by `IsPreBrownianReal.exists_isBrownianReal_modification`.

Sources: K. Siegrist, [The Brownian Bridge](https://www.randomservices.org/random/brown/Bridge.html),
“Definition and Constructions” and “The General Brownian Bridge”, translated and scaled from
`[0, 1]`; M. Giles, [Module 4: Monte Carlo path simulation](https://people.maths.ox.ac.uk/gilesm/mc/module_4/module_4_1.pdf),
pp. 28–36. Siegrist gives the unit-interval construction; Giles is cited for simulation. These
references are not offered as proofs of weak continuity or uniqueness of the path-space
conditional law. -/
theorem_wanted IsBrownianReal.exists_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) (hzero : ∀ ω, W 0 ω = 0)
    (x : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    let I := Set.Icc (0 : ℝ≥0) T
    ∃ X : Ω → C(I, ℝ), ∃ B : ℝ → Ω → C(I, ℝ),
      ∃ ν : ℝ → ProbabilityMeasure C(I, ℝ), ∃ κ : Kernel ℝ C(I, ℝ),
        Measurable X ∧
        (∀ ω t, X ω t = x + W t ω) ∧
        Continuous ν ∧
        IsRegularConditionalDistribution κ X (fun ω ↦ x + W T ω) P ∧
        (∀ y, κ y = (ν y : Measure C(I, ℝ))) ∧
        (∀ κ' : Kernel ℝ C(I, ℝ), ∀ ν' : ℝ → ProbabilityMeasure C(I, ℝ),
          IsRegularConditionalDistribution κ' X (fun ω ↦ x + W T ω) P →
          Continuous ν' → (∀ y, κ' y = (ν' y : Measure C(I, ℝ))) → ν' = ν) ∧
        ∀ y : ℝ, Measurable (B y) ∧
          (ν y : Measure C(I, ℝ)) = P.map (B y) ∧
          IsGaussianProcess (fun t ω ↦ B y ω t) P ∧
          (∀ ω, B y ω ⟨0, ⟨le_rfl, zero_le⟩⟩ = x ∧
            B y ω ⟨T, ⟨zero_le, le_rfl⟩⟩ = y) ∧
          ∀ ω t, B y ω t =
            x + ((t : ℝ≥0) : ℝ) / (T : ℝ) * (y - x) + W t ω -
              ((t : ℝ≥0) : ℝ) / (T : ℝ) * W T ω

end ProbabilityTheory
