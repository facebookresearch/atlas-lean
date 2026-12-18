/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Process.Filtration

/-! # One-period nondominated markets -/

namespace WantedExt.Economics.OnePeriodNondominatedMarket

open MeasureTheory Set
open scoped BigOperators NNReal

private structure MarketVocabulary (Ω : Type*) [m : MeasurableSpace Ω] (d : ℕ) where
  information : Filtration (Fin 2) m
  priceIncrement : {f : Ω → Fin d → ℝ // Measurable f}
  polar : Set Ω → Prop
  quasiSure : (Ω → Prop) → Prop
  noArbitrage : Prop
  dominated : ProbabilityMeasure Ω → Prop
  expectation : ProbabilityMeasure Ω → {f : Ω → EReal // Measurable f} → EReal
  martingaleMeasures : Set (ProbabilityMeasure Ω)
  superhedgingPrice : {f : Ω → ℝ // Measurable f} → EReal

/-- **One-period nondominated market.** On an arbitrary measurable state space, the filtration
at time `0` is trivial and at time `1` is the given measurable space. The family `ℙ` is a nonempty
convex set of probability measures. The initial price `S₀` is a deterministic vector of `d` real
prices, the terminal price `S₁` is measurable, and `ΔS = S₁ - S₀`. A portfolio `H` is a
deterministic vector; its gain is the dot product `H ⋅ ΔS`.

A set is polar if it is contained in a single measurable set null under every prior. A property
is quasi-sure if its failure set is polar. No arbitrage means that every quasi-surely
nonnegative portfolio gain is quasi-surely zero. A probability measure is dominated by the
family if it is absolutely continuous with respect to some member of the family.

For a measurable extended-real payoff, the expectation is the nonnegative integral of its
positive part minus the nonnegative integral of its negative part, with `∞ - ∞ = -∞`.
The martingale measures are the dominated probability measures under which every component of
`ΔS` has expectation zero. For a measurable real claim `f`, the superhedging price is the
extended-real infimum of the real initial capitals `x` for which some portfolio makes
`x + H ⋅ ΔS ≥ f` quasi surely; the empty infimum is `+∞`. The definition does not assert no
arbitrage, existence of a martingale measure, or attainment of the price.

Source: B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated discrete-time models*,
Annals of Applied Probability 25 (2015), 823–859, §§1.1 and 3, Eq. (1.1),
https://doi.org/10.1214/14-AAP1011. -/
public def_wanted onePeriodNondominatedMarket (Ω : Type*) [m : MeasurableSpace Ω] (d : ℕ)
    (ℙ : {P : Set (Measure Ω) // P.Nonempty ∧ Convex ℝ≥0 P ∧ ∀ R ∈ P, IsProbabilityMeasure R})
    (S₀ : Fin d → ℝ) (S₁ : {S : Ω → Fin d → ℝ // Measurable S}) :
    { M : MarketVocabulary Ω d //
      let gain (H : Fin d → ℝ) (ω : Ω) := ∑ j, H j * M.priceIncrement.val ω j
      M.information 0 = ⊥ ∧ M.information 1 = m ∧
      M.priceIncrement.val = (fun ω ↦ S₁.val ω - S₀) ∧
      (∀ B, M.polar B ↔ ∃ A, MeasurableSet A ∧ B ⊆ A ∧ ∀ P ∈ ℙ.val, P A = 0) ∧
      (∀ p, M.quasiSure p ↔ M.polar {ω | ¬ p ω}) ∧
      (M.noArbitrage ↔ ∀ H, M.quasiSure (fun ω ↦ 0 ≤ gain H ω) →
        M.quasiSure (fun ω ↦ gain H ω = 0)) ∧
      (∀ R, M.dominated R ↔ ∃ P ∈ ℙ.val, (R : Measure Ω) ≪ P) ∧
      (∀ R f, M.expectation R f =
        ((∫⁻ ω, (f.val ω).toENNReal ∂(R : Measure Ω)) : EReal) -
        ((∫⁻ ω, (-f.val ω).toENNReal ∂(R : Measure Ω)) : EReal)) ∧
      (∀ Q, Q ∈ M.martingaleMeasures ↔ M.dominated Q ∧ ∀ j : Fin d,
        M.expectation Q ⟨fun ω ↦ (M.priceIncrement.val ω j : EReal),
          measurable_coe_real_ereal.comp
            ((measurable_pi_apply j).comp M.priceIncrement.property)⟩ = 0) ∧
      (∀ f, M.superhedgingPrice f = sInf ((fun x : ℝ ↦ (x : EReal)) ''
        {x | ∃ H, M.quasiSure (fun ω ↦ f.val ω ≤ x + gain H ω)})) }

end WantedExt.Economics.OnePeriodNondominatedMarket
