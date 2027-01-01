/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.StructuredPersistence
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Stochastic persistence criteria for structured populations

We use the path-space formulation of Roth and Schreiber. The present path coordinate drives
one transition; the joint law on paths and states need not be a product measure.
-/

@[expose] public section

namespace Domains.Biology.PopulationDynamics.StructuredPersistence

open Filter MeasureTheory SymbolicDynamics.FullShift Topology
open scoped NNReal

/-- **Stochastic persistence criterion.** Let the environmental path have stationary ergodic
law `Q` on two-sided sequences in a compact Polish space with its Borel σ-algebra. For finitely
many species and stages (positive counts), multiply each species row on the right by its
nonnegative matrix evaluated at the current environment and community. Assume joint continuity,
a fixed zero pattern matching a primitive matrix for each species and a compact set `S` in
which every trajectory eventually remains for every environmental path. A boundary law is a
skew-product invariant probability with marginal `Q`,
concentrated on populations in `S` missing at least one species. Write `rᵢ` for the limsup of
the log maximum row sum of the first `t` projection matrices multiplied in time order, divided
by `t`. Write `rᵢ(μ)` for its integral under the joint law `μ`. The following are equivalent:

1. For every boundary law `μ` some `rᵢ(μ)` is positive.
2. Some strictly positive weights make the weighted sum of `rᵢ(μ)` positive for every ergodic
   boundary law `μ`.
3. Some strictly positive weights make the weighted sum of `rᵢ` positive almost surely for all
   boundary starts in `S` on the same full-measure set of paths.

Under any of these conditions, for every `ε > 0` there is `η > 0` such that almost surely, from
all starts in `S` with every species present, the fraction of times 1 through `t` when some
species has total density at most `η` is at most `ε` for all sufficiently large `t` (depending
on the path and start).

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§2, H1–H4 and Definition 2.1; §3, (4), Theorems 3.1 and 3.4;
§8.1, Definition 8.2, (25) and Theorem 8.5; §8.5, pp. 35–36)][roth2013persistence]. -/
public theorem_wanted stochasticPersistence_criterion {m : ℕ} {n : Fin m → ℕ}
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [CompactSpace E] [MeasurableSpace E]
    [BorelSpace E] (Q : Measure (ℤ → E)) [IsProbabilityMeasure Q]
    (hQ : Ergodic (shift (1 : ℤ)) Q) (A : Projection E n) (S : Set (State n))
    (hA : IsAdmissible A S) :
    let rate := fun (μ : Measure ((ℤ → E) × State n)) (i : Fin m) => ∫ z, growthRate A z i ∂μ
    let invadable := ∀ μ, IsBoundaryLaw A S Q μ → ∃ i, 0 < rate μ i
    let onErgodicLaws := ∃ p : Fin m → ℝ, (∀ i, 0 < p i) ∧
      ∀ μ, IsBoundaryLaw A S Q μ → Ergodic (skew A) μ → 0 < ∑ i, p i * rate μ i
    let onPaths := ∃ p : Fin m → ℝ, (∀ i, 0 < p i) ∧
      ∀ᵐ ω ∂Q, ∀ x ∈ S ∩ nearExtinction 0, 0 < ∑ i, p i * growthRate A (ω, x) i
    (invadable ↔ onErgodicLaws) ∧ (onErgodicLaws ↔ onPaths) ∧ (onPaths → IsPersistent A S Q)

/-- **Single-species threshold.** Suppose a single species with a positive finite number of
stages has continuous nonnegative projection matrices with a fixed primitive zero pattern,
entrywise nonincreasing in the density vector. Assume a stationary ergodic environmental path
law on a compact Polish space with its Borel σ-algebra, and a compact set `S` in which every
trajectory eventually remains. If the limsup of log maximum row sum per step of the ordered
matrix product at zero is almost surely positive, then for each `ε > 0` some `η > 0` makes the
fraction of times 1 through `t` with total density at most `η` eventually at most `ε`, almost
surely for all nonzero starts in `S` (cutoff depending on path and start). If that growth rate
is almost surely negative, the population tends to zero almost surely from each initial state.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§2, H1–H4 and Definition 2.1; §3.1, (4); §5, Theorem 5.1;
§8.1, (24)–(25))][roth2013persistence]. -/
public theorem_wanted singleSpecies_threshold {n : Fin 1 → ℕ}
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [CompactSpace E] [MeasurableSpace E]
    [BorelSpace E] (Q : Measure (ℤ → E)) [IsProbabilityMeasure Q]
    (hQ : Ergodic (shift (1 : ℤ)) Q) (A : Projection E n) (S : Set (State n))
    (hA : IsAdmissible A S) (hanti : ∀ e j k, Antitone (fun x => A e x 0 j k)) :
    ((∀ᵐ ω ∂Q, 0 < growthRate A (ω, 0) 0) → IsPersistent A S Q) ∧
    ((∀ᵐ ω ∂Q, growthRate A (ω, 0) 0 < 0) →
      ∀ x, ∀ᵐ ω ∂Q, Tendsto (fun t => ((skew A)^[t] (ω, x)).2) atTop (𝓝 0))

/-- **Fecundity threshold for the stochastic larva–pupa–adult model.** Take positive cannibalism
coefficients `κel, κea, κpa` and mortalities `μl, μa` strictly between zero and one. At each step
with larvae `l`, pupae `p` and adults `a`, the next counts before stage noise are
`b a exp(-(κel l + κea a)/V)`, `(1 - μl) l`, and `p exp(-κpa a/V) + (1 - μa) a`. Multiply each
by the exponential of its stage log shock. The three shocks and the log of the next volume `V`
form a jointly stationary ergodic process. Almost surely at every time their absolute values
are less than `M > 0` and adult survival after noise is at most `1 - δ` for `δ > 0`.

There is a positive critical fecundity. For each nonnegative `b` below it, every initial state
leads almost surely to extinction in the limit. For each `b` above it, the population persists:
for every `ε > 0` there is `η > 0` such that almost surely, from every nonzero start in the box
with lower corner zero and upper corner `(K, K exp M, K exp(3M)/δ)` where
`K = b exp(2M - 1)/κea`, total density is at most `η` at a fraction at most `ε` of times 1
through `t` for all sufficiently large `t` depending on path and start. If the three shocks agree
almost surely at all times and the larval log shock has mean zero, the threshold is `μa/(1-μl)`.

Source: [G. Roth and S. J. Schreiber, *Persistence in fluctuating environments for interacting
structured populations* (§2, Definition 2.1; §5.1, (14), Theorem 5.2 and its proof,
pp. 10, 12–13)][roth2013persistence]. -/
public theorem_wanted lpa_fecundity_threshold (κel κea κpa μl μa M δ : ℝ)
    (hel : 0 < κel) (hea : 0 < κea) (hpa : 0 < κpa) (hl : μl ∈ Set.Ioo 0 1)
    (ha : μa ∈ Set.Ioo 0 1) (hM : 0 < M) (hδ : 0 < δ)
    (Q : Measure (ℤ → (Fin 3 → ℝ) × ℝ)) [IsProbabilityMeasure Q]
    (hQ : Ergodic (shift (1 : ℤ)) Q)
    (hnoise : ∀ᵐ ω ∂Q, ∀ t, (∀ i, |(ω t).1 i| < M) ∧ |(ω t).2| < M ∧
      (1 - μa) * Real.exp ((ω t).1 2) ≤ 1 - δ) :
    let A := lpaProjection κel κea κpa μl μa
    ∃ c : ℝ, 0 < c ∧
      (∀ b ∈ Set.Ico 0 c, ∀ x, ∀ᵐ ω ∂Q, Tendsto (fun t => ((skew (A b))^[t] (ω, x)).2)
        atTop (𝓝 0)) ∧
      (∀ b, c < b →
        let K := b * Real.exp (2 * M - 1) / κea
        IsPersistent (A b) {x | (x 0 0 : ℝ) ≤ K ∧ (x 0 1 : ℝ) ≤ K * Real.exp M ∧
          (x 0 2 : ℝ) ≤ K * Real.exp (3 * M) / δ} Q) ∧
      ((∀ᵐ ω ∂Q, ∀ t, (ω t).1 0 = (ω t).1 1 ∧ (ω t).1 0 = (ω t).1 2) →
        (∫ ω, (ω 0).1 0 ∂Q) = 0 → c = μa / (1 - μl))

end Domains.Biology.PopulationDynamics.StructuredPersistence
