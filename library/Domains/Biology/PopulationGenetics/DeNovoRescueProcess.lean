/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-!
# The rescue process of successful de novo mutant lineages

Under deterministic wild-type decline, successful mutant lineages arise as a nonhomogeneous
Poisson counting process (`IsRescueProcess`) with intensity `successfulLineageIntensity`, and
`rescueProbability` is the probability that at least one arises.

## References

* M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy Plasmids",
  Genetics 215 (2020), 847–868, "The Model", https://doi.org/10.1534/genetics.119.303012.
* H. A. Orr and R. L. Unckless, "Population extinction and the genetics of adaptation", American
  Naturalist 172 (2008), 160–169, https://doi.org/10.1086/589460.
-/

@[expose] public section

namespace WantedExt.Biology.DeNovoEvolutionaryRescueWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The successful-lineage intensity $\nu\,\lambda_0\,N(t)\,p_{\mathrm{est}}$ under deterministic
wild-type decline $N(t) = \bar N e^{-(\mu_0 - \lambda_0) t}$, with division rate $\lambda_0$, death
rate $\mu_0$, division-associated mutation probability $\nu$ and independent establishment
probability $p_{\mathrm{est}}$ for each single-cell founder. -/
noncomputable def successfulLineageIntensity (Nbar lambda0 mu0 ν pEst t : ℝ) : ℝ :=
  ν * lambda0 * (Nbar * Real.exp (-(mu0 - lambda0) * t)) * pEst

/-- A nonhomogeneous Poisson counting process of successful mutant lineages. It starts
at zero, has nondecreasing paths almost surely and independent increments, and its
increment over $(s,t]$ has a Poisson law whose mean is the positive part of the integral of the
model's intensity over $(s,t]$. -/
def IsRescueProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : ℝ≥0 → Ω → ℕ) (Nbar lambda0 mu0 ν pEst : ℝ) : Prop :=
  (∀ᵐ ω ∂P, C 0 ω = 0) ∧
  (∀ᵐ ω ∂P, Monotone fun t => C t ω) ∧
  HasIndepIncrements C P ∧
  ∀ s t : ℝ≥0, s ≤ t →
    HasLaw (fun ω => C t ω - C s ω)
      (poissonMeasure (Real.toNNReal
        (∫ x in Ioc (s : ℝ) (t : ℝ), successfulLineageIntensity Nbar lambda0 mu0 ν pEst x))) P

/-- Probability of at least one successful lineage at some finite integer observation
time. For a nondecreasing counting path, this detects a lineage arising at any finite time. -/
noncomputable def rescueProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : ℝ≥0 → Ω → ℕ) : ℝ :=
  P.real {ω | ∃ k : ℕ, 0 < C (k : ℝ≥0) ω}

end WantedExt.Biology.DeNovoEvolutionaryRescueWanted
