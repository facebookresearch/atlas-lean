/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Process.Filtration

/-!
# One-period nondominated markets

A one-period market without a reference probability measure, in the setting of Bouchard and Nutz:
a measurable space whose filtration is trivial at time `0`, a set of priors, a deterministic
initial price and a measurable terminal price, together with polar sets, quasi-sure properties,
no arbitrage, domination by the priors, expectations with the convention `∞ - ∞ = -∞`, martingale
measures and the superhedging price.

`vocabulary` builds these objects for any set of measures. `onePeriodNondominatedMarket`, the
market of the source for a nonempty convex set of probability measures, is built from it.

## Implementation notes

`onePeriodNondominatedMarket` realizes the wanted definition of that name, with its full name,
statement and docstring. The structure `MarketVocabulary` that its type uses becomes public here.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated discrete-time models*
  (§§1.1, 1.2 and 3)][bouchard2015arbitrage]
-/

@[expose] public section

namespace WantedExt.Economics.OnePeriodNondominatedMarket

open MeasureTheory Set
open scoped BigOperators NNReal

-- The objects of a one-period market: the filtration, the price increment, polar sets,
-- quasi-sure properties, no arbitrage, domination, expectations, martingale measures and the
-- superhedging price.
structure MarketVocabulary (Ω : Type*) [m : MeasurableSpace Ω] (d : ℕ) where
  information : Filtration (Fin 2) m
  priceIncrement : {f : Ω → Fin d → ℝ // Measurable f}
  polar : Set Ω → Prop
  quasiSure : (Ω → Prop) → Prop
  noArbitrage : Prop
  dominated : ProbabilityMeasure Ω → Prop
  expectation : ProbabilityMeasure Ω → {f : Ω → EReal // Measurable f} → EReal
  martingaleMeasures : Set (ProbabilityMeasure Ω)
  superhedgingPrice : {f : Ω → ℝ // Measurable f} → EReal

-- The filtration that is trivial at time `0` and is the whole σ-algebra at time `1`.
def oneStepFiltration (Ω : Type*) [m : MeasurableSpace Ω] : Filtration (Fin 2) m where
  seq i := if i = 0 then ⊥ else m
  mono' i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all
  le' i := by
    fin_cases i <;> simp

/-- **One-period market vocabulary for a set of measures.** On a measurable space `Ω`, take any
set `ℙ` of measures, a deterministic vector `S₀` of `d` initial prices and a measurable terminal
price `S₁`. The filtration is trivial at time `0` and is the given σ-algebra at time `1`, and
`ΔS = S₁ - S₀`. A portfolio `H` is a deterministic vector, with gain the dot product `H ⋅ ΔS`.

A set is polar if it is contained in a measurable set that every member of `ℙ` gives measure
zero, and a property holds quasi surely if its failure set is polar. No arbitrage means that
every quasi-surely nonnegative portfolio gain is quasi surely zero. A probability measure is
dominated if it is absolutely continuous with respect to some member of `ℙ`.

The expectation of a measurable extended-real payoff is the integral of its positive part minus
the integral of its negative part, with `∞ - ∞ = -∞`. The martingale measures are the dominated
probability measures under which every component of `ΔS` has expectation zero. For a measurable
real claim `f`, the superhedging price is the extended-real infimum of the real initial capitals
`x` for which some portfolio makes `x + H ⋅ ΔS ≥ f` quasi surely; the empty infimum is `+∞`.

Source: [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated discrete-time models*
(§1.1, (1.1), p. 825; §1.2, Definition 1.1, p. 827, and p. 828; §3,
pp. 834–835)][bouchard2015arbitrage], there for a nonempty convex set of probability measures in
the one-period setting of §3. Polar sets and quasi-sure properties are defined there for any set
of probability measures, the empty set included (§1.1). For a set of measures that are not all
probability measures, the vocabulary is formulated here. -/
noncomputable def vocabulary (Ω : Type*) [m : MeasurableSpace Ω] (d : ℕ) (ℙ : Set (Measure Ω))
    (S₀ : Fin d → ℝ) (S₁ : {S : Ω → Fin d → ℝ // Measurable S}) : MarketVocabulary Ω d :=
  let ΔS : Ω → Fin d → ℝ := fun ω ↦ S₁.val ω - S₀
  let gain (H : Fin d → ℝ) (ω : Ω) : ℝ := ∑ j, H j * ΔS ω j
  let polar (B : Set Ω) : Prop := ∃ A, MeasurableSet A ∧ B ⊆ A ∧ ∀ P ∈ ℙ, P A = 0
  let quasiSure (p : Ω → Prop) : Prop := polar {ω | ¬ p ω}
  let dominated (R : ProbabilityMeasure Ω) : Prop := ∃ P ∈ ℙ, (R : Measure Ω) ≪ P
  let expectation (R : ProbabilityMeasure Ω) (f : {f : Ω → EReal // Measurable f}) : EReal :=
    ((∫⁻ ω, (f.val ω).toENNReal ∂(R : Measure Ω)) : EReal) -
      ((∫⁻ ω, (-f.val ω).toENNReal ∂(R : Measure Ω)) : EReal)
  have hΔS : Measurable ΔS := S₁.property.sub measurable_const
  { information := oneStepFiltration Ω
    priceIncrement := ⟨ΔS, hΔS⟩
    polar := polar
    quasiSure := quasiSure
    noArbitrage := ∀ H, quasiSure (fun ω ↦ 0 ≤ gain H ω) → quasiSure (fun ω ↦ gain H ω = 0)
    dominated := dominated
    expectation := expectation
    martingaleMeasures := {Q | dominated Q ∧ ∀ j : Fin d,
      expectation Q ⟨fun ω ↦ (ΔS ω j : EReal),
        measurable_coe_real_ereal.comp ((measurable_pi_apply j).comp hΔS)⟩ = 0}
    superhedgingPrice := fun f ↦ sInf ((fun x : ℝ ↦ (x : EReal)) ''
      {x | ∃ H, quasiSure (fun ω ↦ f.val ω ≤ x + gain H ω)}) }

-- The docstring of `vocabulary` describes these declarations.
attribute [nolint docBlame] MarketVocabulary MarketVocabulary.information
  MarketVocabulary.priceIncrement MarketVocabulary.polar MarketVocabulary.quasiSure
  MarketVocabulary.noArbitrage MarketVocabulary.dominated MarketVocabulary.expectation
  MarketVocabulary.martingaleMeasures MarketVocabulary.superhedgingPrice oneStepFiltration

-- Built from `vocabulary` for the set of priors `ℙ.val`.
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
noncomputable def onePeriodNondominatedMarket (Ω : Type*) [m : MeasurableSpace Ω] (d : ℕ)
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
        {x | ∃ H, M.quasiSure (fun ω ↦ f.val ω ≤ x + gain H ω)})) } :=
  ⟨vocabulary Ω d ℙ.val S₀ S₁, rfl, rfl, rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, Iff.rfl,
    fun _ ↦ Iff.rfl, fun _ _ ↦ rfl, fun _ ↦ Iff.rfl, fun _ ↦ rfl⟩

end WantedExt.Economics.OnePeriodNondominatedMarket
