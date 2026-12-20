/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import MathlibExt.Probability.SpinGlass.SherringtonKirkpatrick

/-!
# Poisson-diluted Ising model

We use the same Boolean spins as the Sherrington–Kirkpatrick model. Each interaction
acts on an ordered tuple of sites, not a subset: several inputs can see the same spin.
-/

@[expose] public section

namespace MathlibExt.Probability.PoissonDilutedIsing

open MeasureTheory ProbabilityTheory
open SherringtonKirkpatrick (spin)
open scoped NNReal

/-- A table of real log weights for the `p` input spins, with `true` representing `+1`. -/
abbrev Interaction (p : ℕ+) := (Fin p → Bool) → ℝ

/-- The edge count and a sequence of interactions paired with their ordered site labels.
Only the initial segment of length equal to the count contributes to the log weight. -/
abbrev Disorder (N p : ℕ+) := ℕ × (ℕ → Interaction p × (Fin p → Fin N))

/-- Slots for the joint disorder law, finite-volume quantities and cavity weights at
positive size `N` and positive arity `p`. The construction `model` fills all six slots. -/
structure Observables (N p : ℕ+) where
  /-- Joint probability measure on the count and marked edges. -/
  law : ProbabilityMeasure (Disorder N p)
  /-- Log weight of a spin configuration for one realisation of the disorder. -/
  logWeight : Disorder N p → (Fin N → Bool) → ℝ
  /-- Expected log partition function per site, using the totalised real integral. -/
  pressure : ℝ
  /-- Single-spin mass at a trial field. -/
  cavityMass : ℝ → Bool → ℝ
  /-- Weight averaged over all input spins at the given trial fields. -/
  edgeWeight : Interaction p → (Fin p → ℝ) → ℝ
  /-- Weight averaged over the inputs other than the specified coordinate. -/
  message : Interaction p → (Fin p → ℝ) → Fin p → Bool → ℝ

/-- **Poisson-diluted Ising energy and conditional cavity weights.** For positive integers
`N, p`, density `α > 0`, interaction law `ν` and fixed site fields `h`, take a Poisson count
`M` of mean `α N`, independently of a sequence of independent edges. Each edge draws a table
`θ` from `ν` and `p` independent uniform sites with replacement, independently of the table.
The log weight `H(σ)` sums the first `M` tables evaluated at their selected spins and adds
`∑ i, h i * spin (σ i)`. Pressure is `E[log ∑ σ, exp (H(σ))] / N`; the real integral is zero
by convention if the log partition function is not integrable.

At field `x` the mass of spin `s = ±1` is `Q(x,s) = exp (x s) / (2 cosh x)`. The edge weight
averages `exp (θ(s))` under the product of these masses at the `p` trial fields. The message
at `j` fixes the spin there and averages over the other coordinates only, without a factor
for `j` and without taking a logarithm.

Source: ATLAS roadmap, *Poisson-diluted Ising energy and conditional cavity weights*
(`graph/roadmap/StatisticalMechanics/spin-glasses/poisson-diluted-ising-law.md`,
opening paragraph, line 3). -/
noncomputable def model {N p : ℕ+} (α : ℝ) (hα : 0 < α) (ν : Measure (Interaction p))
    [IsProbabilityMeasure ν] (h : Fin N → ℝ) : Observables N p :=
  let rate : ℝ≥0 := ⟨α * (N : ℕ), mul_nonneg hα.le (Nat.cast_nonneg _)⟩
  let law : Measure (Disorder N p) := (poissonMeasure rate).prod
    (Measure.infinitePi fun _ : ℕ => ν.prod
      (Measure.pi fun _ : Fin p => uniformOn (Set.univ : Set (Fin N))))
  let H (ω : Disorder N p) (σ : Fin N → Bool) : ℝ :=
    (∑ k ∈ Finset.range ω.1, (ω.2 k).1 (σ ∘ (ω.2 k).2)) + ∑ i, h i * spin (σ i)
  let Q (x : ℝ) (s : Bool) := Real.exp (x * spin s) / (2 * Real.cosh x)
  { law := ⟨law, by unfold law; infer_instance⟩
    logWeight := H
    pressure := (∫ ω, Real.log (∑ σ : Fin N → Bool, Real.exp (H ω σ)) ∂law) / (N : ℕ)
    cavityMass := Q
    edgeWeight := fun θ x => ∑ s : Fin p → Bool, Real.exp (θ s) * ∏ i, Q (x i) (s i)
    message := fun θ x j b => ∑ s : Fin p → Bool with s j = b,
      Real.exp (θ s) * ∏ i ∈ Finset.univ.erase j, Q (x i) (s i) }

end MathlibExt.Probability.PoissonDilutedIsing
