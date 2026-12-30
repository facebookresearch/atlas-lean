/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNRegeneration
public import MathlibExt.Probability.BranchingProcess.LogisticTwoType

/-!
# Stochastic reactions in interacting compartments

A list records the ordered contents; its image in `Multiset` records the multiplicities of
content vectors, including the multiplicity of the all-zero vector. Thus `[]` and `[0]`
represent different populations. The rate measures below count events, including a chemical
firing that leaves the content unchanged. They can be used with the countable-state jump–hold
construction in `MathlibExt.Probability.LogisticBranching`.

The model follows the ATLAS page *Recurrence and stationary law of reaction networks within
interacting compartments*, Model (RNIC). The page leaves the daughter law and the bookkeeping
of positions unspecified. We allow any content-conserving split law and keep the relative order
of unaffected compartments.
-/

@[expose] public section

open MeasureTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal

namespace Domains.Biology.Dynamics.InteractingCompartments

/-- The molecule counts for the `d` species in one compartment. -/
abbrev Content (d : ℕ) := Fin d → ℕ

/-- The ordered population has the discrete measurable space. -/
scoped instance instOrderedMeasurableSpace (d : ℕ) : MeasurableSpace (List (Content d)) := ⊤

/-- The histogram of contents has the discrete measurable space. -/
scoped instance instCoarseMeasurableSpace (d : ℕ) : MeasurableSpace (Multiset (Content d)) := ⊤

/-- Compartment dynamics, independent of the number of molecules. -/
structure Rates where
  /-- Arrival rate for the population. -/
  inflow : ℝ≥0
  /-- Removal rate per compartment. -/
  exit : ℝ≥0
  /-- Coagulation rate per unordered pair of distinct compartments. -/
  merge : ℝ≥0
  /-- Fragmentation rate per compartment. -/
  fission : ℝ≥0

/-- Rates of changes in the compartment count. Each arrival or fission increases it by one;
exits and mergers decrease it by one. The downward rate is zero at zero. -/
noncomputable def countRates (κ : Rates) (n : ℕ) : Measure ℕ :=
  (κ.inflow + n * κ.fission) • Measure.dirac (n + 1) +
    (n * κ.exit + n.choose 2 * κ.merge) • Measure.dirac (n - 1)

/-- For each parent content, the distribution of the two daughters, conserving each species. -/
abbrev SplitLaw (d : ℕ) :=
  (x : Content d) → PMF {p : Content d × Content d // p.1 + p.2 = x}

variable {d : ℕ} {ρ : Type*} [Fintype ρ] (κ : Rates) (M : StochasticCRN (Fin d) ρ)
  (μ : PMF (Content d)) (split : SplitLaw d)

/-- Event rates for ordered populations. An arrival appends a draw from `μ`. At position `i`
there are separate clocks for exit, fission and chemistry. Fission replaces the parent with the
first daughter and appends the other. The chemistry clock has the local total propensity and
uses the local reaction kernel. For each `i < j`, merging replaces `i` by the sum and deletes
`j`. Positions, not distinct content values, index the clocks. -/
noncomputable def orderedRates (xs : List (Content d)) : Measure (List (Content d)) :=
  κ.inflow • (μ.map fun x => xs ++ [x]).toMeasure +
    ∑ i : Fin xs.length,
      (κ.exit • Measure.dirac (xs.eraseIdx i) +
        κ.fission • ((split (xs.get i)).map fun p => xs.set i p.1.1 ++ [p.1.2]).toMeasure +
        (M.totalRate (xs.get i)).toNNReal • ((M.jumpPMF (xs.get i)).map (xs.set i)).toMeasure +
        ∑ j : Fin xs.length with i < j,
          κ.merge • Measure.dirac ((xs.set i (xs.get i + xs.get j)).eraseIdx j))

/-- Rates for histograms: enumerate the compartments, apply the ordered event rules and forget
positions. `n.count x` is the number of compartments with content `x` and `n.card` the total. -/
noncomputable def coarseRates (n : Multiset (Content d)) : Measure (Multiset (Content d)) :=
  (orderedRates κ M μ split n.toList).map (fun xs : List (Content d) => (xs : Multiset _))

/-- The count process has finite event rate at every count. -/
instance instFiniteCountRates (n : ℕ) : IsFiniteMeasure (countRates κ n) := by
  unfold countRates
  infer_instance

/-- The ordered system has finite event rate at each population, even for infinite-support
inflow and unbounded propensities. -/
instance instFiniteOrderedRates (xs : List (Content d)) :
    IsFiniteMeasure (orderedRates κ M μ split xs) := by
  unfold orderedRates
  infer_instance

/-- Each coarse population also has finite event rate. -/
instance instFiniteCoarseRates (n : Multiset (Content d)) :
    IsFiniteMeasure (coarseRates κ M μ split n) := by
  unfold coarseRates
  infer_instance

section Chain

open Filter
open MathlibExt.Biology.Dynamics StochasticCRNRegeneration
open MathlibExt.Probability.LogisticBranching

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  (Q : S → Measure S)

/-- From every starting state the jump times tend to infinity almost surely. The jump–hold
construction counts a rate-one self-loop at zero or infinite total rate; the compartment rate
measures above are finite. -/
def Nonexplosive : Prop :=
  ∀ x, ∀ᵐ ω ∂JumpHold.inputMeasure (jumpPMF Q),
    Tendsto (JumpHold.jumpTime (holdRate Q) x ω) atTop atTop

/-- Starting the jump–hold chain with law `π` gives law `π` at every nonnegative time.
This uses `LogisticBranching.path`, which returns the initial state after explosion. -/
def Stationary (π : PMF S) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (law Q π.toMeasure).map (fun ω => path Q ω t) = π.toMeasure

variable [DecidableEq S]

/-- Starting at `x`, the jump chain visits `x` again almost surely at a strictly positive step.
The initial state is visit zero; a self-loop counts as a return. -/
def RecurrentAt (x : S) : Prop :=
  ∀ᵐ ω ∂JumpHold.inputMeasure (jumpPMF Q), visit x x 1 ω ≠ ⊤

/-- The jump chain returns to `x` almost surely and the elapsed time to its first return is
integrable. This concerns time, not the number of steps. Recurrence is required separately
since an infinite visit index converts to zero. -/
def PositiveRecurrentAt (x : S) : Prop :=
  RecurrentAt Q x ∧
    StochasticCRNErgodicity.IsPositiveRecurrent (JumpHold.inputMeasure (jumpPMF Q))
      (fun k ω => JumpHold.jumpTime (holdRate Q) x ω (visit x x k ω).toNat)

end Chain

end Domains.Biology.Dynamics.InteractingCompartments
