/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup

/-!
# Phase transitions of chase-escape SIR dynamics on the complete graph
-/

@[expose] public section

namespace WantedExt.Biology.ChaseEscapeCompleteGraphWanted

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics BoundedContinuousFunction ENNReal

/-- Configurations of the complete graph `K_{N+2}` on `N + 2` vertices, with states
`0` susceptible, `1` infected and `2` recovered. -/
abbrev Configuration (N : ℕ) := Fin (N + 2) → Fin 3

/-- The number of vertices of `K_{N+2}` in state `i` in the configuration `ξ`. -/
def stateCount (N : ℕ) (i : Fin 3) (ξ : Configuration N) : ℕ :=
  (univ.filter fun v => ξ v = i).card

/-- For `lam ≥ 0`, the total rate of a single transition `ξ → η` of the chase-escape process of
infection rate `lam` on `K_{N+2}`, stopped once no susceptible or no infected vertex remains: a
susceptible vertex `v` turns infected at `lam` times the number of its infected neighbours,
an infected vertex `v` turns recovered at the number of its recovered neighbours, the
neighbours of `v` being all the other vertices, and every rate out of an absorbing
configuration is `0`. -/
noncomputable def jumpRate (N : ℕ) (lam : ℝ) (ξ η : Configuration N) : ℝ :=
  if stateCount N 0 ξ = 0 ∨ stateCount N 1 ξ = 0 then 0
  else ∑ v : Fin (N + 2),
    ((if ξ v = 0 ∧ η = Function.update ξ v 1 then
        lam * ((univ.filter fun u => u ≠ v ∧ ξ u = 1).card : ℝ) else 0) +
      (if ξ v = 1 ∧ η = Function.update ξ v 2 then
        ((univ.filter fun u => u ≠ v ∧ ξ u = 2).card : ℝ) else 0))

/-- The rate matrix of the stopped chase-escape process of infection rate `lam` on `K_{N+2}`:
off the diagonal the single-transition rates, and on the diagonal minus the total rate out of
the configuration. It is a rate matrix (`IsRateMatrix`) whenever `lam ≥ 0`. -/
noncomputable def rateMatrix (N : ℕ) (lam : ℝ) :
    Matrix (Configuration N) (Configuration N) ℝ :=
  fun ξ η => if η = ξ then -∑ ζ ∈ univ.erase ξ, jumpRate N lam ξ ζ else jumpRate N lam ξ η

/-- The initial configuration of `K_{N+2}`: the vertex `0` is infected, the vertex `1` is
recovered, and the remaining `N` vertices are susceptible. -/
def initialConfiguration (N : ℕ) : Configuration N :=
  fun v => if v = 0 then 1 else if v = 1 then 2 else 0

/-- For `lam ≥ 0`, `IsFinalLaw N lam ν` says that `ν` is the law of the configuration of `K_{N+2}`
at absorption: for every configuration `ξ`, the probability of being at `ξ` at time `t`, for the
continuous-time Markov chain with generator `rateMatrix N lam` started from
`initialConfiguration N`, tends to `ν {ξ}` as `t` tends to infinity. -/
def IsFinalLaw (N : ℕ) (lam : ℝ) (ν : ProbabilityMeasure (Configuration N)) : Prop :=
  ∀ ξ : Configuration N,
    Tendsto (fun t => ctmcTransition (rateMatrix N lam) t (initialConfiguration N) ξ) atTop
      (𝓝 (ν.toMeasure.real {ξ}))

/-- The law of `E ^ a`, for `E` an exponential variable of parameter `1`. -/
noncomputable def expPowLaw (a : ℝ) : Measure ℝ := (expMeasure 1).map fun x => x ^ a

/-- The law of an exponential variable with a random rate: draw `Θ` of law `expPowLaw (1 / lam)`
and then, conditionally on `Θ`, an exponential variable of rate `Θ`. Equivalently it is the law of
`E / Θ` for a unit exponential variable `E` independent of `Θ`. It is the mixture of the laws
`expMeasure θ` over `θ` distributed as `expPowLaw (1 / lam)`. -/
noncomputable def expRandomRateLaw (lam : ℝ) : Measure ℝ :=
  (expPowLaw (1 / lam)).bind expMeasure

/-- The measure `(1/2) δ₁ + (1 + x)⁻² 1_[0,1](x) dx` on `ℝ`: an atom of mass `1/2` at `1`
together with the measure of density `(1 + x)⁻²` on `[0, 1]`, itself of total mass `1/2`. -/
noncomputable def recoveredCriticalLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 +
    (volume.restrict (Set.Icc 0 1)).withDensity fun x => ENNReal.ofReal (1 / (1 + x) ^ 2)

/-- The measure `(1/2) δ₀ + (2 - x)⁻² 1_[0,1](x) dx` on `ℝ`: an atom of mass `1/2` at `0`
together with the measure of density `(2 - x)⁻²` on `[0, 1]`, itself of total mass `1/2`. -/
noncomputable def infectedCriticalLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
    (volume.restrict (Set.Icc 0 1)).withDensity fun x => ENNReal.ofReal (1 / (2 - x) ^ 2)

/-- **Phase transitions of chase-escape SIR dynamics on the complete graph.** Let `lam > 0`
and, for every `N`, let `ν N` be the law of the configuration at absorption of the
chase-escape process of infection rate `lam` on `K_{N+2}` started with one infected, one
recovered and `N` susceptible vertices and stopped once no susceptible or no infected vertex
remains. Write `S⁽ᴺ⁾`, `I⁽ᴺ⁾` and `R⁽ᴺ⁾` for the numbers `stateCount N 0`, `stateCount N 1`
and `stateCount N 2` of susceptible, infected and recovered vertices at absorption. Then, as
`N → ∞`:

* the probability that no susceptible vertex remains at absorption, that is, that the
  infection has reached the whole graph, tends to `0` for `lam < 1`, to `1/2` for `lam = 1`
  and to `1` for `lam > 1`;
* for `lam < 1`, both `S⁽ᴺ⁾ / N ^ (1 - lam)` and `(N - R⁽ᴺ⁾) / N ^ (1 - lam)` converge in
  distribution to `expPowLaw lam`, and `I⁽ᴺ⁾` tends to `0` in probability;
* for `lam = 1`, `ℙ(S⁽ᴺ⁾ = i)` tends to `1 / 2 ^ (i + 1)` for every `i ≥ 0`, `R⁽ᴺ⁾ / N`
  converges in distribution to `recoveredCriticalLaw` and `I⁽ᴺ⁾ / N` converges in
  distribution to `infectedCriticalLaw`;
* for `lam > 1`, `S⁽ᴺ⁾` tends to `0` in probability and both `R⁽ᴺ⁾ / N ^ (1 / lam)` and
  `(N - I⁽ᴺ⁾) / N ^ (1 / lam)` converge in distribution to `expRandomRateLaw lam`;
* the mean final numbers have two further transitions inside `0 < lam < 1`: `𝔼[I⁽ᴺ⁾]` tends
  to `0` for `lam < 1/2`, tends to `1` for `lam = 1/2` and is equivalent to
  `Γ(1 + 1/lam) N ^ (2 - 1/lam) / 2` for `1/2 < lam < 1`, while `N - 𝔼[R⁽ᴺ⁾]` is equivalent
  to `Γ(lam + 1) N ^ (1 - lam)` for `lam < (√5 - 1)/2`, to
  `(Γ(1 + 1/lam) / 2 + Γ(lam + 1)) N ^ ((3 - √5)/2)` at `lam = (√5 - 1)/2` and to
  `Γ(1 + 1/lam) N ^ (2 - 1/lam) / 2` for `(√5 - 1)/2 < lam < 1`; and `𝔼[I⁽ᴺ⁾]` is
  equivalent to `(1 - log 2) N` for `lam = 1`.

Convergence in distribution is stated through the integrals of the bounded continuous
functions on `ℝ`, and convergence in probability to `0` through the probabilities that the
quantity exceeds a positive `ε`.

Source: Igor Kortchemski, "A predator-prey SIR type dynamics on large complete graphs with
three phase transitions", Stochastic Processes and their Applications 125(3) (2015),
886-917, https://doi.org/10.1016/j.spa.2014.10.005; arXiv:1312.5678, Theorems 1-4 of the
Introduction and Theorem 6 (i) and Theorem 7 (i)-(ii) of Section 4.1. The limit law of
`I⁽ᴺ⁾ / N` at `lam = 1` carries the atom of mass `1/2` at `0` that the source's display (5)
leaves out, since the infection dies out with limiting probability `1/2` and then
`I⁽ᴺ⁾ = 0`. -/
theorem_wanted phase_transitions (lam : ℝ) (hlam : 0 < lam)
    (ν : ∀ N : ℕ, ProbabilityMeasure (Configuration N))
    (hν : ∀ N : ℕ, IsFinalLaw N lam (ν N)) :
    ((lam < 1 →
        Tendsto (fun N => (ν N).toMeasure.real {ξ | stateCount N 0 ξ = 0}) atTop (𝓝 0)) ∧
      (lam = 1 →
        Tendsto (fun N => (ν N).toMeasure.real {ξ | stateCount N 0 ξ = 0}) atTop (𝓝 (1 / 2))) ∧
      (1 < lam →
        Tendsto (fun N => (ν N).toMeasure.real {ξ | stateCount N 0 ξ = 0}) atTop (𝓝 1))) ∧
    (lam < 1 →
      (∀ g : ℝ →ᵇ ℝ, Tendsto
          (fun N => ∫ ξ, g ((stateCount N 0 ξ : ℝ) / (N : ℝ) ^ (1 - lam)) ∂(ν N).toMeasure)
          atTop (𝓝 (∫ x, g x ∂expPowLaw lam))) ∧
        (∀ g : ℝ →ᵇ ℝ, Tendsto
          (fun N => ∫ ξ, g (((N : ℝ) - stateCount N 2 ξ) / (N : ℝ) ^ (1 - lam))
            ∂(ν N).toMeasure)
          atTop (𝓝 (∫ x, g x ∂expPowLaw lam))) ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun N => (ν N).toMeasure.real {ξ | ε < (stateCount N 1 ξ : ℝ)})
            atTop (𝓝 0)) ∧
    (lam = 1 →
      (∀ i : ℕ, Tendsto (fun N => (ν N).toMeasure.real {ξ | stateCount N 0 ξ = i})
          atTop (𝓝 ((1 : ℝ) / 2 ^ (i + 1)))) ∧
        (∀ g : ℝ →ᵇ ℝ, Tendsto
          (fun N => ∫ ξ, g ((stateCount N 2 ξ : ℝ) / (N : ℝ)) ∂(ν N).toMeasure)
          atTop (𝓝 (∫ x, g x ∂recoveredCriticalLaw))) ∧
        ∀ g : ℝ →ᵇ ℝ, Tendsto
          (fun N => ∫ ξ, g ((stateCount N 1 ξ : ℝ) / (N : ℝ)) ∂(ν N).toMeasure)
          atTop (𝓝 (∫ x, g x ∂infectedCriticalLaw))) ∧
    (1 < lam →
      (∀ ε : ℝ, 0 < ε →
          Tendsto (fun N => (ν N).toMeasure.real {ξ | ε < (stateCount N 0 ξ : ℝ)})
            atTop (𝓝 0)) ∧
        (∀ g : ℝ →ᵇ ℝ, Tendsto
          (fun N => ∫ ξ, g ((stateCount N 2 ξ : ℝ) / (N : ℝ) ^ (1 / lam)) ∂(ν N).toMeasure)
          atTop (𝓝 (∫ x, g x ∂expRandomRateLaw lam))) ∧
        ∀ g : ℝ →ᵇ ℝ, Tendsto
          (fun N => ∫ ξ, g (((N : ℝ) - stateCount N 1 ξ) / (N : ℝ) ^ (1 / lam))
            ∂(ν N).toMeasure)
          atTop (𝓝 (∫ x, g x ∂expRandomRateLaw lam))) ∧
    ((lam < 1 / 2 →
        Tendsto (fun N => ∫ ξ, (stateCount N 1 ξ : ℝ) ∂(ν N).toMeasure) atTop (𝓝 0)) ∧
      (lam = 1 / 2 →
        Tendsto (fun N => ∫ ξ, (stateCount N 1 ξ : ℝ) ∂(ν N).toMeasure) atTop (𝓝 1)) ∧
      (1 / 2 < lam → lam < 1 →
        (fun N => ∫ ξ, (stateCount N 1 ξ : ℝ) ∂(ν N).toMeasure) ~[atTop]
          fun N => Real.Gamma (1 + 1 / lam) * (N : ℝ) ^ (2 - 1 / lam) / 2) ∧
      (lam < (Real.sqrt 5 - 1) / 2 →
        (fun N : ℕ => (N : ℝ) - ∫ ξ, (stateCount N 2 ξ : ℝ) ∂(ν N).toMeasure) ~[atTop]
          fun N => Real.Gamma (lam + 1) * (N : ℝ) ^ (1 - lam)) ∧
      (lam = (Real.sqrt 5 - 1) / 2 →
        (fun N : ℕ => (N : ℝ) - ∫ ξ, (stateCount N 2 ξ : ℝ) ∂(ν N).toMeasure) ~[atTop]
          fun N => (Real.Gamma (1 + 1 / lam) / 2 + Real.Gamma (lam + 1)) *
            (N : ℝ) ^ ((3 - Real.sqrt 5) / 2)) ∧
      ((Real.sqrt 5 - 1) / 2 < lam → lam < 1 →
        (fun N : ℕ => (N : ℝ) - ∫ ξ, (stateCount N 2 ξ : ℝ) ∂(ν N).toMeasure) ~[atTop]
          fun N => Real.Gamma (1 + 1 / lam) * (N : ℝ) ^ (2 - 1 / lam) / 2) ∧
      (lam = 1 →
        (fun N => ∫ ξ, (stateCount N 1 ξ : ℝ) ∂(ν N).toMeasure) ~[atTop]
          fun N => (1 - Real.log 2) * (N : ℝ)))

end WantedExt.Biology.ChaseEscapeCompleteGraphWanted
