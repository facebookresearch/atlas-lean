/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.MinMax
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

/-!
# Persistence of the dominant type in the Liggett–Schinazi model

Liggett and Schinazi model the viral types of a phylogeny by a birth–death process. With `N`
types alive, a new type is born at rate `λ N` and a death occurs at rate `N`, except that a lone
type cannot die. Each type receives an independent fitness with a continuous law at birth, and a
death removes the type of smallest fitness. The **maximal type** at a time is the type of largest
fitness then alive.

The process is built here from an i.i.d. sequence of steps `(E_k, U_k, F_k)`: an `Exp(1)` clock
`E_k`, a uniform choice `U_k ∈ [0, 1]` and a fitness `F_k` of law `μ` (`stepLaw`). With the
population `p_k` after `k` events, of size `N`, the next event comes after the holding time
`E_k / q(N)`, where `q(N) = λ N + N` for `N ≥ 2` and `q(1) = λ` (`totalRate`); it is a birth,
of a type with fitness `F_k`, when `N = 1` or `U_k q(N) < λ N`, and otherwise the death of the
least fit type (`event`, `population`, `eventTime`, `populationAt`).

`maximalType_persistence` states the theorem of Liggett and Schinazi, that, starting with one
independent `μ`-distributed type and for `0 < α < 1`, the maximal types at times `α t` and `t`
coincide with limiting probability `α` when `0 < λ ≤ 1` and `0` when `λ > 1`,
together with the analysis of the critical case `λ = 1` by Bartoszek and Krzemiński: the law of
the hitting time of one type from two types solves a renewal equation, its truncated moments grow as
stated,
and the time of the `n`-th return to a single type is asymptotic to `n log n` in probability.

## References

* T. M. Liggett and R. B. Schinazi, *A stochastic model for phylogenetic trees*, Journal of
  Applied Probability 46 (2009), 601–607, Theorem 1 and Lemma 3.
* K. Bartoszek and M. Krzemiński, *Critical case stochastic phylogenetic tree model via the
  Laplace transform*, Demonstratio Mathematica 47(2) (2014), 474–481,
  <https://doi.org/10.2478/dema-2014-0038>; numbering from arXiv:1304.7919: Theorem 1.1,
  Lemmas 2.1 and 2.2, equation (3.2) and Section 3.
-/

@[expose] public section

namespace WantedExt.Biology.LiggettSchinaziDominantTypeWanted

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped ENNReal unitInterval

/-- **Population of the Liggett–Schinazi model.** The list of the viral types alive, each recorded
as a pair `(i, f)` of a label `i` and its fitness `f`.

Source: T. M. Liggett and R. B. Schinazi, J. Appl. Probab. 46 (2009), 601–607; K. Bartoszek and
M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919, Section 1. -/
abbrev Population : Type := List (ℕ × ℝ)

/-- **Randomness of one event.** A triple `(E, U, F)`: the clock `E`, the choice `U ∈ [0, 1]`
between a birth and a death, and the fitness `F` of a type born at that event.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Section 1 (the model). -/
abbrev Step : Type := ℝ × I × ℝ

/-- **Total event rate.** With `N` types alive, the rate of the next event, `λ N + N` when
`N ≥ 2`, the birth rate `λ N` plus the death rate `N`, and `λ N` when `N ≤ 1`, since a lone type
cannot die.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Section 1. -/
noncomputable def totalRate (lam : ℝ) (N : ℕ) : ℝ :=
  lam * N + if 2 ≤ N then (N : ℝ) else 0

/-- **Death of the least fit type.** The population `p` with its type of smallest fitness removed,
the first one in the list when several share that fitness; the empty population is unchanged.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Section 1. -/
noncomputable def removeLeastFit (p : Population) : Population :=
  match p.argmin (fun x => x.2) with
  | none => p
  | some x => p.erase x

/-- **One event.** At the population `p` of size `N`, with choice `u` and fitness `f`: a birth,
appending the type `(i, f)` with the given label `i`, when `N < 2` or `u q(N) < λ N`
(`q = totalRate λ`); otherwise the death of the least fit type (`removeLeastFit`). For `λ > 0`,
`N ≥ 1` and `u` uniform on `[0, 1]` given `p`, the birth has probability `λ N / q(N)`; the empty
population always has a birth.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Section 1. -/
noncomputable def event (lam : ℝ) (i : ℕ) (u : I) (f : ℝ) (p : Population) : Population :=
  if p.length < 2 ∨ (u : ℝ) * totalRate lam p.length < lam * p.length then p ++ [(i, f)]
  else removeLeastFit p

/-- **Population after `k` events.** Started from the population `p₀`, with steps `ω`, the
population after `k` events: event `k` uses the choice and the fitness of `ω k`, and the type it
creates, if any, has the label `p₀.length + k`.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Section 1. -/
noncomputable def population (lam : ℝ) (p₀ : Population) (ω : ℕ → Step) : ℕ → Population
  | 0 => p₀
  | k + 1 => event lam (p₀.length + k) (ω k).2.1 (ω k).2.2 (population lam p₀ ω k)

/-- **Event times.** `T_0 = 0` and `T_{k+1} = T_k + E_k / q(N_k)`, with `E_k` the clock of
`ω k`, `N_k` the size of the population after `k` events and `q = totalRate λ`: when `q(N_k) > 0`
and `E_k` is `Exp(1)` given the earlier events, an exponential holding time of rate `q(N_k)`.
Division by `0` gives `0`.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Section 1. -/
noncomputable def eventTime (lam : ℝ) (p₀ : Population) (ω : ℕ → Step) : ℕ → ℝ
  | 0 => 0
  | k + 1 => eventTime lam p₀ ω k + (ω k).1 / totalRate lam (population lam p₀ ω k).length

/-- **Population at time `t`.** The population after the `k`-th event, for the least `k` with
`t < T_{k+1}` (`eventTime`), so the population after `k` events on `[T_k, T_{k+1})` when the event
times increase. When no such `k` exists (event times bounded by `t`), `sInf ∅ = 0` gives `p₀`.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Section 1. -/
noncomputable def populationAt (lam : ℝ) (p₀ : Population) (ω : ℕ → Step) (t : ℝ) :
    Population :=
  population lam p₀ ω (sInf {k | t < eventTime lam p₀ ω (k + 1)})

/-- **Maximal type.** The label of the type of largest fitness in the population, the first one in
the list when several share that fitness; `none` for the empty population.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Theorem 1.1. -/
noncomputable def maximalType (p : Population) : Option ℕ :=
  (p.argmax (fun x => x.2)).map Prod.fst

/-- **Law of one step.** For a fitness law `μ`: the clock `Exp(1)`, the choice uniform on
`[0, 1]` and the fitness of law `μ`, independent.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Section 1. -/
noncomputable def stepLaw (μ : Measure ℝ) : Measure Step :=
  (expMeasure 1).prod ((volume : Measure I).prod μ)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (stepLaw μ) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold stepLaw
  infer_instance

/-- **Law of the steps.** The i.i.d. sequence of steps of law `stepLaw μ`.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Section 1. -/
noncomputable def stepsLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure (ℕ → Step) :=
  Measure.infinitePi fun _ : ℕ => stepLaw μ

/-- **Hitting time of a single type.** The infimum, in `ℝ≥0∞`, of the event times `T_k` for which
the population after `k` events has exactly one type; it is `∞` if that never happens. For
nonnegative clocks and positive total rates the event times increase, and this is the first such
time.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Section 1 and Lemma 2.1 (the hitting times `H_i` of the state `1`). -/
noncomputable def hittingTimeOne (lam : ℝ) (p₀ : Population) (ω : ℕ → Step) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (_ : (population lam p₀ ω k).length = 1), ENNReal.ofReal (eventTime lam p₀ ω k)

/-- **Time of the `n`-th return to a single type.** For `n ≥ 1`, nonnegative clocks and positive
total rates, the event time `T_k` of the `n`-th event `k ≥ 1` after which exactly one type is
alive, in `ℝ≥0∞`; it is `∞` if there are fewer than `n` such events.

Source: K. Bartoszek and M. Krzemiński, Demonstr. Math. 47(2) (2014), 474–481, arXiv:1304.7919,
Section 1 (`T_n = τ_1 + ⋯ + τ_n`, with `τ_i` the times between visits to the state `1`). -/
noncomputable def returnTime (lam : ℝ) (p₀ : Population) (ω : ℕ → Step) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (_ : 0 < k ∧ (population lam p₀ ω k).length = 1 ∧
      ((Finset.Icc 1 k).filter fun j => (population lam p₀ ω j).length = 1).card = n),
    ENNReal.ofReal (eventTime lam p₀ ω k)

/-- **Persistence of the dominant type in the Liggett–Schinazi model.** Let the fitness law `μ`
be a probability measure on `ℝ` with no atoms (`μ {x} = 0` for every `x`).

1. Let `λ > 0`, start from one type whose fitness `F₀` has law `μ`, independent of the steps,
   and let `0 < α < 1`. Then, as `t → ∞`, the probability that the maximal types at times `α t`
   and `t` coincide tends to `α` if `λ ≤ 1` and to `0` if `λ > 1`.
2. Let `λ = 1`, let `H` be the hitting time of a single type from two types (labelled `0` and
   `1`, with fitnesses `0` and `1`; the sizes of the populations do not depend on the fitnesses)
   and `F(t) = P(H ≤ t)`. Then
   * `F(t) = 2 t / (1 + t)³ + ∫₀ᵗ 2 / (1 + t - y)³ F(y) dy` for every `t ≥ 0`;
   * `F` is differentiable at every `t > 0`, and as `h → ∞`,
     `∫₀ʰ t F'(t) dt ∼ log h` and `∫₀ʰ t² F'(t) dt ∼ h`;
   * `t (1 - F(t)) → 1` as `t → ∞`;
   * started from one type (labelled `0`, with fitness `0`), the time `T_n` of the `n`-th return
     to a single type satisfies `T_n / (n log n) → 1` in probability: for every `ε > 0`,
     `P((1 - ε) n log n ≤ T_n ≤ (1 + ε) n log n) → 1` as `n → ∞`.

Here `F'` is `deriv F`, and `log` is the natural logarithm.

Source: T. M. Liggett and R. B. Schinazi, J. Appl. Probab. 46 (2009), 601–607, Theorem 1
(item 1) and Lemma 3 (the last clause of item 2); K. Bartoszek and M. Krzemiński, Demonstr. Math.
47(2) (2014), 474–481, arXiv:1304.7919, Theorem 1.1 (item 1, restating Liggett and Schinazi),
Lemma 2.1, Lemma 2.2, equation (3.2) and Section 3 (item 2), whose proof corrects that of
Liggett and Schinazi at `λ = 1`. -/
public theorem_wanted maximalType_persistence (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x, μ {x} = 0) :
    (∀ lam : ℝ, 0 < lam → ∀ α ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun t : ℝ => (μ.prod (stepsLaw μ)).real {ω : ℝ × (ℕ → Step) |
          maximalType (populationAt lam [(0, ω.1)] ω.2 (α * t)) =
            maximalType (populationAt lam [(0, ω.1)] ω.2 t)}) atTop
        (𝓝 (if lam ≤ 1 then α else 0))) ∧
    (∀ F : ℝ → ℝ,
      (∀ t, F t = (stepsLaw μ).real
        {ω | hittingTimeOne 1 [(0, 0), (1, 1)] ω ≤ ENNReal.ofReal t}) →
      (∀ t, 0 ≤ t → F t = 2 * t / (1 + t) ^ 3 + ∫ y in (0 : ℝ)..t, 2 / (1 + t - y) ^ 3 * F y) ∧
      (∀ t, 0 < t → DifferentiableAt ℝ F t) ∧
      (fun h => ∫ t in (0 : ℝ)..h, t * deriv F t) ~[atTop] Real.log ∧
      (fun h => ∫ t in (0 : ℝ)..h, t ^ 2 * deriv F t) ~[atTop] id ∧
      Tendsto (fun t => t * (1 - F t)) atTop (𝓝 1)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (stepsLaw μ).real
      {ω | ENNReal.ofReal ((1 - ε) * (n * Real.log n)) ≤ returnTime 1 [(0, 0)] ω n ∧
        returnTime 1 [(0, 0)] ω n ≤ ENNReal.ofReal ((1 + ε) * (n * Real.log n))}) atTop (𝓝 1)

end WantedExt.Biology.LiggettSchinaziDominantTypeWanted
