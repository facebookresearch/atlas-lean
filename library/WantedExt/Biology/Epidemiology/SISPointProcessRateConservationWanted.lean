/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# Rate conservation for the stationary SIS process on a Poisson point process

Individuals are the points of a homogeneous Poisson point process of intensity `λ` in the plane
`ℝ²`, possibly moving. Each is susceptible or infected. An infected individual recovers at rate
`β`, and a susceptible individual at `x` is infected at rate `α I_Φ(x)`, where `I_Φ(x)` is the
number of infected individuals at distance at most `a` from `x`. In a regime that is stationary in
time and space, with `Φ` and `Ψ` the point processes of infected and susceptible individuals, `p`
the fraction of individuals that are infected and `E⁰_Ψ` the Palm expectation at a typical
susceptible individual, which needs `Ψ` to have positive finite intensity, the rate conservation
principle gives `p β = (1 - p) α E⁰_Ψ[I_Φ(0)]` (Baccelli–Ramesan, Lemma 1). Under the repulsion
inequality `E⁰_Ψ[I_Φ(0)] ≤ E[I_Φ(0)]` this gives, for `α μ > 0` with `μ = λ π a²`, that
`p ≤ 1 - β / (α μ)` whenever `p > 0`, and hence no infected individuals at all
when `β > α μ`: the bound `β_c ≤ α μ` on the critical recovery rate (their Lemma 2).

## Encoding

* `Population`: individuals labelled by `ℕ`, each with a position in `ℝ²` and a state
  (`true`: infected) at every real time. A Poisson point process of positive intensity on the
  plane has infinitely many points almost surely, so a labelling by `ℕ` loses nothing.
* `IsHomogeneousPoisson`: the positions at time `0` form a homogeneous Poisson point process of
  intensity `λ` (counts of disjoint bounded Borel sets are independent Poisson variables of means
  `λ` times their areas).
* `IsTimeSpaceStationary`: the law of the configuration of individuals seen from any time `t` and
  any point `x`, each individual marked by its displacement and state at all times relative to
  `t`, does not depend on `t` and `x`.
* `IsSISDynamics`: relative to a filtration that contains the history of positions and states,
  each individual's state path is right-continuous with left limits, its switches from
  susceptible to infected have intensity `α I_Φ(x)` at its position `x` while it is susceptible,
  and its switches from infected to susceptible have intensity `β` while it is infected, in the
  sense of stochastic intensities of counting processes (Brémaud, Ch. II). Motion is
  arbitrary (jointly measurable and adapted) and may depend on the states; the source's motion is
  independent of the epidemic, and it notes that motion plays no role in the lemma.
* `infectedFraction` and `palmMean` are ratios of means over the unit disc, the reference window,
  at time `0`: the intensity of `Φ` relative to that of all individuals, and, when `Ψ` has positive
  finite intensity and the numerator is finite, the Palm expectation at a typical point of `Ψ` by
  Mecke's definition. Both are totalized: with no susceptible individuals `palmMean` is `0`.

## References

* F. Baccelli and N. Ramesan, "A computational framework for evaluating the role of mobility on
  the propagation of epidemics on point processes", *Journal of Mathematical Biology* 84 (2022),
  4, https://doi.org/10.1007/s00285-021-01692-1; preprint arXiv:2009.08515, Section 1.1 (the
  model) and Section 3 (Lemma 1, the repulsion conjecture, Lemma 2).
* P. Brémaud, *Point Processes and Queues: Martingale Dynamics*, Springer (1981), Ch. II
  (stochastic intensity).
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2017),
  Def. 3.1 (Poisson processes) and Ch. 9 (the Palm distribution of a stationary point process).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SISPointProcessRateConservationWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The Euclidean plane `ℝ²`, in which the individuals move. -/
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A population of individuals labelled by `ℕ` on a sample space `Ω`: at each real time `t`,
`position n t ω` is where individual `n` is and `infected n t ω` is its state, `true` for infected
and `false` for susceptible. -/
structure Population (Ω : Type*) where
  /-- The position of individual `n` at time `t`. -/
  position : ℕ → ℝ → Ω → Plane
  /-- The state of individual `n` at time `t`: `true` for infected, `false` for susceptible. -/
  infected : ℕ → ℝ → Ω → Bool

namespace Population

variable {Ω : Type*} (X : Population Ω)

/-- The point process `Ξ_t` of all individuals at time `t`: the counting measure with one atom at
the position of each individual. -/
noncomputable def points (t : ℝ) (ω : Ω) : Measure Plane :=
  Measure.sum fun n => Measure.dirac (X.position n t ω)

/-- The point process `Φ_t` of the infected individuals at time `t`. -/
noncomputable def infectedPoints (t : ℝ) (ω : Ω) : Measure Plane :=
  Measure.sum fun n => if X.infected n t ω then Measure.dirac (X.position n t ω) else 0

/-- The point process `Ψ_t` of the susceptible individuals at time `t`. -/
noncomputable def susceptiblePoints (t : ℝ) (ω : Ω) : Measure Plane :=
  Measure.sum fun n => if X.infected n t ω then 0 else Measure.dirac (X.position n t ω)

/-- `I_Φ(x)`: the number of infected individuals at distance at most `a` from the point `x` at
time `t` (possibly `∞`). -/
noncomputable def infectedWithin (a : ℝ≥0) (t : ℝ) (ω : Ω) (x : Plane) : ℝ≥0∞ :=
  X.infectedPoints t ω (Metric.closedBall x a)

/-- The rate at which individual `n` is infected at time `t`: `α I_Φ(x)` at its position `x` when
it is susceptible, and `0` when it is infected. -/
noncomputable def infectionRate (α a : ℝ≥0) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  if X.infected n t ω then 0 else α * X.infectedWithin a t ω (X.position n t ω)

/-- The rate at which individual `n` recovers at time `t`: `β` when it is infected, and `0` when
it is susceptible. -/
noncomputable def recoveryRate (β : ℝ≥0) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  if X.infected n t ω then β else 0

/-- The times `r` in `(s, t]` at which the state of individual `n` switches to `b`: its state is
`b` at time `r` and `!b` at all times in some interval `(r - ε, r)`. For `b = true` these are its
infections, for `b = false` its recoveries. -/
def switchTimes (b : Bool) (n : ℕ) (s t : ℝ) (ω : Ω) : Set ℝ :=
  {r | r ∈ Set.Ioc s t ∧ X.infected n r ω = b ∧ ∀ᶠ q in 𝓝[<] r, X.infected n q ω = !b}

/-- The configuration seen from time `t` and from the point `x`: one atom for each individual, at
its position at time `t` translated by `-x`, marked by its path relative to time `t`, namely its
displacement from that position and its state at each time `t + s`. -/
noncomputable def configurationFrom (t : ℝ) (x : Plane) (ω : Ω) :
    Measure (Plane × (ℝ → Plane × Bool)) :=
  Measure.sum fun n => Measure.dirac (X.position n t ω - x,
    fun s => (X.position n (t + s) ω - X.position n t ω, X.infected n (t + s) ω))

end Population

/-- The random counting measure `η` is a homogeneous Poisson point process of intensity `lam` on
the plane, in the sense of Last–Penrose, Def. 3.1, for the intensity measure `lam` times area: for
pairwise disjoint bounded Borel sets `B₁, …, B_k` the counts `η(B₁), …, η(B_k)` are independent,
and each `η(B_i)` has the Poisson law of mean `lam` times the area of `B_i`.

Source: G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press
(2017), Def. 3.1. -/
def IsHomogeneousPoisson {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam : ℝ≥0)
    (η : Ω → Measure Plane) : Prop :=
  ∀ (k : ℕ) (B : Fin k → Set Plane), (∀ i, MeasurableSet (B i)) →
    (∀ i, Bornology.IsBounded (B i)) → Pairwise (Function.onFun Disjoint B) →
    iIndepFun (fun i ω => η ω (B i)) P ∧
      ∀ i, P.map (fun ω => η ω (B i)) =
        (poissonMeasure (lam * (volume (B i)).toNNReal)).map (fun k : ℕ => (k : ℝ≥0∞))

/-- The population is in a regime that is stationary in time and in space: the configuration seen
from time `0` and the origin is almost everywhere measurable, and the configuration seen from any
time `t` and any point `x` (`Population.configurationFrom`) has the same law. The marks carry each
individual's displacement and state at all times, so the joint motion and states of all
individuals are stationary, not only the point processes at each time.

Source: F. Baccelli and N. Ramesan, *J. Math. Biol.* 84 (2022), 4,
https://doi.org/10.1007/s00285-021-01692-1, Section 3.1 ("time-space stationary regime"). -/
def IsTimeSpaceStationary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Population Ω) : Prop :=
  AEMeasurable (X.configurationFrom 0 0) P ∧
    ∀ (t : ℝ) (x : Plane), P.map (X.configurationFrom t x) = P.map (X.configurationFrom 0 0)

/-- SIS dynamics with pairwise infection rate `α`, infection radius `a` and recovery rate `β`,
relative to the filtration `𝔽`:

* positions and states are jointly measurable in time and outcome, and adapted to `𝔽`, so `𝔽`
  contains the history of the population; the motion is otherwise arbitrary;
* each state path is right-continuous with left limits;
* the infections of each individual `n` have `𝔽`-intensity `Population.infectionRate`
  (`α I_Φ(x)` at its position `x` while susceptible) and its recoveries have `𝔽`-intensity
  `Population.recoveryRate` (`β` while infected): for all times `s ≤ t` and every event `F` of
  `𝔽 s`, the mean number of switches in `(s, t]` on `F` equals the mean of the integral of the
  rate over `(s, t]` on `F`, both in `[0, ∞]`.

This is the stochastic intensity of a counting process (Brémaud, Ch. II), here for the two
counting processes of each individual's switches.

Sources: F. Baccelli and N. Ramesan, *J. Math. Biol.* 84 (2022), 4,
https://doi.org/10.1007/s00285-021-01692-1, Section 1.1; P. Brémaud, *Point Processes and
Queues: Martingale Dynamics*, Springer (1981), Ch. II. -/
structure IsSISDynamics {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (𝔽 : Filtration ℝ mΩ) (α β a : ℝ≥0) (X : Population Ω) : Prop where
  measurable_position : ∀ n, Measurable fun q : ℝ × Ω => X.position n q.1 q.2
  measurable_infected : ∀ n, Measurable fun q : ℝ × Ω => X.infected n q.1 q.2
  adapted_position : ∀ n t, Measurable[𝔽 t] (X.position n t)
  adapted_infected : ∀ n t, Measurable[𝔽 t] (X.infected n t)
  rightContinuous : ∀ n ω t, ∀ᶠ s in 𝓝[≥] t, X.infected n s ω = X.infected n t ω
  leftLimit : ∀ n ω t, ∃ b, ∀ᶠ s in 𝓝[<] t, X.infected n s ω = b
  infection_intensity : ∀ n (s t : ℝ), s ≤ t → ∀ F, MeasurableSet[𝔽 s] F →
    ∫⁻ ω in F, ((X.switchTimes true n s t ω).encard : ℝ≥0∞) ∂P =
      ∫⁻ ω in F, (∫⁻ r in Set.Ioc s t, X.infectionRate α a n r ω) ∂P
  recovery_intensity : ∀ n (s t : ℝ), s ≤ t → ∀ F, MeasurableSet[𝔽 s] F →
    ∫⁻ ω in F, ((X.switchTimes false n s t ω).encard : ℝ≥0∞) ∂P =
      ∫⁻ ω in F, (∫⁻ r in Set.Ioc s t, X.recoveryRate β n r ω) ∂P

-- The unit disc, the reference window for intensities and Palm means.
local notation "window" => Metric.ball (0 : Plane) 1

/-- The stationary fraction `p` of infected individuals, read at time `0`: the mean number of
infected individuals in the unit disc divided by the mean number of individuals there, that is the
intensity of `Φ_0` divided by that of `Ξ_0`. -/
noncomputable def infectedFraction {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Population Ω) : ℝ :=
  (∫⁻ ω, X.infectedPoints 0 ω window ∂P).toReal / (∫⁻ ω, X.points 0 ω window ∂P).toReal

/-- The totalized window ratio of `g` over the points of `ψ`: the mean of the sum of `g ω y` over
the points `y` of `ψ ω` in the unit disc, divided by the mean number of points of `ψ` in the unit
disc, both read as real numbers. Suppose that the points of `ψ`, marked by `g`, are jointly
stationary under translations, where `g ω y` is the value at the origin of a quantity seen from
`y`, as `I_Φ(y)` is for `I_Φ(0)`. Suppose also that the intensity of `ψ` is positive and finite and
that the numerator is finite. Then this is the Palm expectation `E⁰_ψ` of that quantity at a typical
point, by Mecke's definition of the Palm distribution, and any other window of positive finite area
gives the same value. For an empty process the value is `0`; an infinite mean is also read as `0`.

Source: G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press
(2017), Ch. 9. -/
noncomputable def palmMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : Ω → Measure Plane) (g : Ω → Plane → ℝ≥0∞) : ℝ :=
  (∫⁻ ω, ∫⁻ y in window, g ω y ∂(ψ ω) ∂P).toReal / (∫⁻ ω, ψ ω window ∂P).toReal

/-- **Rate conservation for the stationary SIS process on a Poisson point process.** Let
individuals labelled by `ℕ` move in the plane, each susceptible or infected at each real time,
on a probability space with a filtration `𝔽`. Assume that their positions at time `0` form a
homogeneous Poisson point process of intensity `λ = lam`, that their motion and states are
stationary in time and space (`IsTimeSpaceStationary`), and that they follow SIS dynamics relative
to `𝔽` (`IsSISDynamics`): with any jointly measurable, adapted motion, each infected individual
recovers at rate `β`, and each susceptible individual at position `x` is infected at rate
`α I_Φ(x)`, where `I_Φ(x)` is the number of infected individuals at distance at most `a` from `x`;
the parameters `α`, `β` and `a` are nonnegative, zero allowed, and the Poisson hypothesis forces
`λ > 0`, as `ℕ`-many individuals cannot all avoid every bounded set. Let
`p = infectedFraction P X` be the stationary fraction of infected individuals and `E⁰_Ψ[I_Φ(0)]`
the window ratio `palmMean` of `I_Φ` over the susceptible individuals at time `0`: the Palm mean at
a typical susceptible individual when their intensity is positive and finite and the numerator is
finite, and `0` when there are no susceptible individuals. Let `μ = λ π a²`. Then

* `p β = (1 - p) α E⁰_Ψ[I_Φ(0)]`;
* if the repulsion inequality `E⁰_Ψ[I_Φ(0)] ≤ E[I_Φ(0)]` holds, with `E[I_Φ(0)]` the mean number
  of infected individuals at distance at most `a` from the origin at time `0`, then
  `p ≤ 1 - β / (α μ)` whenever `p > 0`, and `p = 0` whenever `β > α μ`.

The last clause is the form of `β_c ≤ α μ` that the source gives after Lemma 2: if `β > α μ`, the
only stationary regime has no infected individuals. Its Section 2 identifies the critical recovery
rate `β_c` as the rate above which the maximal stationary regime has no infected individuals. In
Lean, `β / 0 = 0`, so the bound on `p` says nothing when `α μ = 0`.

The source states Lemma 1 for a stationary regime with or without its random waypoint motion,
which is independent of the epidemic, and after Lemma 2 notes that motion plays no role there and
that the Poisson assumption is not used. Here the motion is arbitrary and may depend on the states,
a case the source does not treat. The source leaves the repulsion inequality as a conjecture backed
by simulations.

Source: F. Baccelli and N. Ramesan, "A computational framework for evaluating the role of mobility
on the propagation of epidemics on point processes", *Journal of Mathematical Biology* 84 (2022),
4, https://doi.org/10.1007/s00285-021-01692-1; preprint arXiv:2009.08515, Section 1.1 and
Section 3 (Lemma 1, the repulsion conjecture, Lemma 2). -/
theorem_wanted rate_conservation_and_threshold_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝔽 : Filtration ℝ mΩ) (lam α β a : ℝ≥0)
    (X : Population Ω) (hPoisson : IsHomogeneousPoisson P lam (X.points 0))
    (hstat : IsTimeSpaceStationary P X) (hSIS : IsSISDynamics P 𝔽 α β a X) :
    infectedFraction P X * β =
        (1 - infectedFraction P X) * α * palmMean P (X.susceptiblePoints 0) (X.infectedWithin a 0) ∧
      (palmMean P (X.susceptiblePoints 0) (X.infectedWithin a 0) ≤
          (∫⁻ ω, X.infectedWithin a 0 ω 0 ∂P).toReal →
        (0 < infectedFraction P X →
            infectedFraction P X ≤ 1 - β / (α * (lam * Real.pi * (a : ℝ) ^ 2))) ∧
          ((α : ℝ) * (lam * Real.pi * (a : ℝ) ^ 2) < β → infectedFraction P X = 0))

end WantedExt.Biology.Epidemiology.SISPointProcessRateConservationWanted
