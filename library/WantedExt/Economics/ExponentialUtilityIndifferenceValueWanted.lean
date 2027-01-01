/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Data.EReal.Basic

@[expose] public section

namespace WantedExt.Economics.ExponentialUtilityIndifferenceValueWanted

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

def IsSemimartingale (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (S : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  StronglyAdapted ℱ S ∧ (∀ᵐ ω ∂P, IsCadlag (fun t => S t ω)) ∧
    ∃ M A : ℝ≥0 → Ω → Fin d → ℝ,
      StronglyAdapted ℱ A ∧
      (∀ᵐ ω ∂P, IsCadlag (fun t => M t ω) ∧ IsCadlag (fun t => A t ω)) ∧
      Locally (fun X => Martingale X ℱ P) ℱ M P ∧
      (∀ᵐ ω ∂P, ∀ t, BoundedVariationOn (fun s => A s ω) (Set.Icc 0 t)) ∧
      ∀ᵐ ω ∂P, ∀ t, S t ω = M t ω + A t ω

def TendstoUCP (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P {ω | ∃ s ≤ t, ε < |X n s ω - Y s ω|}) atTop (𝓝 0)

def IsBoundedPredictable (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (θ : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  IsStronglyPredictable ℱ θ ∧ ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ t > 0, ‖θ t ω‖ ≤ K

def IsLocallyBoundedPredictable (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (θ : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  IsStronglyPredictable ℱ θ ∧
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧
      ∀ n, ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        0 < t → (t : WithTop ℝ≥0) ≤ τ n ω → ‖θ t ω‖ ≤ K

structure ElementaryStrategy (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) where
  size : ℕ
  time : Fin (size + 1) → Ω → WithTop ℝ≥0
  stopping : ∀ i, IsStoppingTime ℱ (time i)
  ordered : ∀ ω, Monotone (fun i => time i ω)
  holding : Fin size → Ω → Fin d → ℝ
  measurable : ∀ i, StronglyMeasurable[(stopping i.castSucc).measurableSpace] (holding i)
  bounded : ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ i, ‖holding i ω‖ ≤ K

open Classical in
noncomputable def elementaryIntegrand (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (e : ElementaryStrategy Ω d P ℱ) : ℝ≥0 → Ω → Fin d → ℝ :=
  fun t ω => ∑ i : Fin e.size,
    if e.time i.castSucc ω < (t : WithTop ℝ≥0) ∧
        (t : WithTop ℝ≥0) ≤ e.time i.succ ω then e.holding i ω else 0

noncomputable def elementaryIntegral (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (S : ℝ≥0 → Ω → Fin d → ℝ) (e : ElementaryStrategy Ω d P ℱ) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω => ∑ i : Fin e.size, ∑ j : Fin d, e.holding i ω j *
    (stoppedProcess S (e.time i.succ) t ω j -
      stoppedProcess S (e.time i.castSucc) t ω j)

open Classical in
noncomputable def truncateIntegrand (Ω : Type*) (d : ℕ)
    (θ : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ) : ℝ≥0 → Ω → Fin d → ℝ :=
  fun t ω => if ‖θ t ω‖ ≤ (n : ℝ) then θ t ω else 0

def IntegralDomainCriterion (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (gains : (ℝ≥0 → Ω → Fin d → ℝ) → ℝ≥0 → Ω → ℝ)
    (θ : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  IsStronglyPredictable ℱ θ ∧
    ∀ k : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n, IsStronglyPredictable ℱ (k n)) →
      (∀ n, ∀ᵐ ω ∂P, ∀ t > 0, |k n t ω| ≤ 1) →
      (∀ᵐ ω ∂P, ∀ t > 0, Tendsto (fun n => k n t ω) atTop (𝓝 0)) →
      (∀ n, IsBoundedPredictable Ω d P ℱ (fun t ω => k n t ω • θ t ω)) →
      TendstoUCP Ω P (fun n => gains (fun t ω => k n t ω • θ t ω)) 0

structure IsStochasticIntegral (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (S : ℝ≥0 → Ω → Fin d → ℝ)
    (sIntegrable : Set (ℝ≥0 → Ω → Fin d → ℝ))
    (gains : (ℝ≥0 → Ω → Fin d → ℝ) → ℝ≥0 → Ω → ℝ) : Prop where
  elementary : ∀ e : ElementaryStrategy Ω d P ℱ,
    elementaryIntegrand Ω d P ℱ e ∈ sIntegrable ∧
      ∀ᵐ ω ∂P, ∀ t,
        gains (elementaryIntegrand Ω d P ℱ e) t ω = elementaryIntegral Ω d P ℱ S e t ω
  zero : (0 : ℝ≥0 → Ω → Fin d → ℝ) ∈ sIntegrable ∧
    ∀ᵐ ω ∂P, ∀ t, gains 0 t ω = 0
  linear : ∀ θ ∈ sIntegrable, ∀ η ∈ sIntegrable, ∀ a b : ℝ,
    (fun t ω => a • θ t ω + b • η t ω) ∈ sIntegrable ∧
      ∀ᵐ ω ∂P, ∀ t,
        gains (fun s ξ => a • θ s ξ + b • η s ξ) t ω =
          a * gains θ t ω + b * gains η t ω
  regular : ∀ θ ∈ sIntegrable, StronglyAdapted ℱ (gains θ) ∧
    ∀ᵐ ω ∂P, IsCadlag (fun t => gains θ t ω) ∧ gains θ 0 ω = 0
  congr : ∀ θ ∈ sIntegrable, ∀ η,
    IsStronglyPredictable ℱ η → (∀ᵐ ω ∂P, ∀ t > 0, θ t ω = η t ω) →
      η ∈ sIntegrable ∧ ∀ᵐ ω ∂P, ∀ t, gains θ t ω = gains η t ω
  locallyBounded : ∀ θ, IsLocallyBoundedPredictable Ω d P ℱ θ → θ ∈ sIntegrable
  boundedConvergence : ∀ θ : ℕ → ℝ≥0 → Ω → Fin d → ℝ,
    (∀ n, IsStronglyPredictable ℱ (θ n)) →
    (∃ K : ℝ, ∀ n, ∀ᵐ ω ∂P, ∀ t > 0, ‖θ n t ω‖ ≤ K) →
    (∀ᵐ ω ∂P, ∀ t > 0, Tendsto (fun n => θ n t ω) atTop (𝓝 0)) →
      TendstoUCP Ω P (fun n => gains (θ n)) 0
  maximalDomain : ∀ θ, θ ∈ sIntegrable ↔ IntegralDomainCriterion Ω d P ℱ gains θ
  truncation : ∀ θ ∈ sIntegrable,
    TendstoUCP Ω P (fun n => gains (truncateIntegrand Ω d θ n)) (gains θ)
  dominatedConvergence : ∀ θ ∈ sIntegrable, ∀ k : ℕ → ℝ≥0 → Ω → ℝ,
    (∀ n, IsStronglyPredictable ℱ (k n)) →
    (∀ n, ∀ᵐ ω ∂P, ∀ t > 0, |k n t ω| ≤ 1) →
    (∀ᵐ ω ∂P, ∀ t > 0, Tendsto (fun n => k n t ω) atTop (𝓝 0)) →
      (∀ n, (fun t ω => k n t ω • θ t ω) ∈ sIntegrable) ∧
        TendstoUCP Ω P (fun n => gains (fun t ω => k n t ω • θ t ω)) 0

def equivalentLocalMartingaleMeasures (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (S : ℝ≥0 → Ω → Fin d → ℝ) : Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    Locally (fun X => Martingale X ℱ Q) ℱ S Q}

def finiteEntropyMartingaleMeasures (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (S : ℝ≥0 → Ω → Fin d → ℝ) : Set (Measure Ω) :=
  {Q ∈ equivalentLocalMartingaleMeasures Ω d P ℱ S | InformationTheory.klDiv Q P < ⊤}

/-- A minimal entropy martingale measure `QE` and its density process `ZE` on `[0,T]` satisfy
`QE ∈ 𝒫ᵉ,ᶠ` and `klDiv QE P ≤ klDiv Q P` for every `Q ∈ 𝒫ᵉ,ᶠ`, where
`𝒫ᵉ,ᶠ = finiteEntropyMartingaleMeasures Ω d P ℱ S`.
For every `t ≤ T`, `ZE t` is `ℱ t`-measurable and
`ZE t = E_P[(dQE/dP).toReal | ℱ t]` almost surely under `P`.
The density increment notation is `ZE_(t,T) = ZE T / ZE t`.

Source: M. Mania and M. Schweizer, "Dynamic exponential utility indifference valuation",
The Annals of Applied Probability 15(3):2113–2143 (2005), Section 1,
https://doi.org/10.1214/105051605000000395. -/
def IsMinimalEntropyMartingaleMeasure (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (S : ℝ≥0 → Ω → Fin d → ℝ) (T : ℝ≥0)
    (QE : Measure Ω) (ZE : ℝ≥0 → Ω → ℝ) : Prop :=
  QE ∈ finiteEntropyMartingaleMeasures Ω d P ℱ S ∧
    (∀ Q ∈ finiteEntropyMartingaleMeasures Ω d P ℱ S,
      InformationTheory.klDiv QE P ≤ InformationTheory.klDiv Q P) ∧
    ∀ t ≤ T, Measurable[ℱ t] (ZE t) ∧
      ZE t =ᵐ[P] P[fun ω => (QE.rnDeriv P ω).toReal | ℱ t]

def admissibleStrategies (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (S : ℝ≥0 → Ω → Fin d → ℝ)
    (sIntegrable : Set (ℝ≥0 → Ω → Fin d → ℝ))
    (gains : (ℝ≥0 → Ω → Fin d → ℝ) → ℝ≥0 → Ω → ℝ) :
    Set (ℝ≥0 → Ω → Fin d → ℝ) :=
  {θ | IsStronglyPredictable ℱ θ ∧ θ ∈ sIntegrable ∧
    ∀ Q ∈ finiteEntropyMartingaleMeasures Ω d P ℱ S, Martingale (gains θ) ℱ Q}

noncomputable def conditionalUtility (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) (α : ℝ) (W : Ω → ℝ) : Ω → EReal :=
  fun ω => -((⨆ n : ℕ, ENNReal.ofReal
    (P[fun η => min (Real.exp (-α * W η)) (n : ℝ) | m] ω)) : EReal)

def IsDynamicValue (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (Θ : Set (ℝ≥0 → Ω → Fin d → ℝ))
    (gains : (ℝ≥0 → Ω → Fin d → ℝ) → ℝ≥0 → Ω → ℝ)
    (T t : ℝ≥0) (α : ℝ) (B x : Ω → ℝ) (v : Ω → EReal) : Prop :=
  Measurable[ℱ t] v ∧
    (∀ θ ∈ Θ, conditionalUtility Ω P (ℱ t) α
      (fun ω => x ω + (gains θ T ω - gains θ t ω) - B ω) ≤ᵐ[P] v) ∧
    ∀ u : Ω → EReal, Measurable[ℱ t] u →
      (∀ θ ∈ Θ, conditionalUtility Ω P (ℱ t) α
        (fun ω => x ω + (gains θ T ω - gains θ t ω) - B ω) ≤ᵐ[P] u) →
      v ≤ᵐ[P] u

/-- The superreplication price process of a real `ℱ T`-measurable, essentially bounded claim
`B` is specified by `Cstar t = ess sup_{Q ∈ 𝒫ᵉ} E_Q[B | ℱ t]` for every `t ≤ T`, where
`𝒫ᵉ = equivalentLocalMartingaleMeasures Ω d P ℱ S`.
Each `Cstar t` is `ℱ t`-measurable, dominates `E_Q[B | ℱ t]` almost surely under `P` for every
`Q ∈ 𝒫ᵉ`, and is almost surely no larger than any other `ℱ t`-measurable real upper bound
of all these conditional expectations. The conditional expectations use `Q`; the almost-sure
comparisons use `P`, which is equivalent to each `Q ∈ 𝒫ᵉ`.

Source: M. Mania and M. Schweizer, "Dynamic exponential utility indifference valuation",
The Annals of Applied Probability 15(3):2113–2143 (2005), Section 6.2,
https://doi.org/10.1214/105051605000000395. -/
def IsSuperreplicationPriceProcess (Ω : Type*) [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (S : ℝ≥0 → Ω → Fin d → ℝ) (T : ℝ≥0)
    (B : Ω → ℝ) (Cstar : ℝ≥0 → Ω → ℝ) : Prop :=
  Measurable[ℱ T] B ∧ MemLp B ⊤ P ∧
    ∀ t ≤ T, Measurable[ℱ t] (Cstar t) ∧
      (∀ Q ∈ equivalentLocalMartingaleMeasures Ω d P ℱ S,
        Q[B | ℱ t] ≤ᵐ[P] Cstar t) ∧
      ∀ u : Ω → ℝ, Measurable[ℱ t] u →
        (∀ Q ∈ equivalentLocalMartingaleMeasures Ω d P ℱ S,
          Q[B | ℱ t] ≤ᵐ[P] u) →
        Cstar t ≤ᵐ[P] u

/-- The exponential utility indifference value process for a probability space with a complete,
right-continuous filtration `ℱ`, a locally bounded, adapted càdlàg `ℝ^d`-valued semimartingale `S`,
and a finite horizon `T`, with `S t = S (min t T)`. A semimartingale is decomposed into a local
martingale and an adapted càdlàg process of finite variation on compact time intervals.
Let `𝒫ᵉ` be the equivalent probability measures under which `S` is a local martingale and
`𝒫ᵉ,ᶠ = {Q ∈ 𝒫ᵉ | klDiv Q P < ∞}`; this latter set is assumed nonempty.
Assume `α > 0` and that the real terminal claim `B` is `ℱ T`-measurable and essentially bounded.

The domain `sIntegrable` and scalar gains operator are identified with stochastic integration
against `S` by `IsStochasticIntegral`. For bounded elementary predictable holdings
`θ = ∑ᵢ ξᵢ 1_(τᵢ,τᵢ₊₁]`, where the ordered `τᵢ` are stopping times and `ξᵢ` is bounded and
`ℱ_(τᵢ)`-measurable, `gains θ t = ∑ᵢ ∑ⱼ ξᵢⱼ (Sⱼ(t ∧ τᵢ₊₁) - Sⱼ(t ∧ τᵢ))` indistinguishably.
The operator is linear, respects indistinguishability on positive times, starts at zero and
has adapted càdlàg outputs. It includes every locally bounded predictable integrand and sends
uniformly bounded predictable sequences converging pointwise to zero outside one null set
to zero in uniform convergence on compact intervals in probability (ucp).
Its maximal domain consists exactly of predictable `θ` for which every sequence of predictable
scalar multipliers `kₙ`, with `|kₙ| ≤ 1`, `kₙ → 0` pointwise outside one null set and each `kₙ θ`
bounded, satisfies `gains (kₙ θ) → 0` in ucp. On this domain, `gains θ` is the ucp limit of
`gains (θ 1_{‖θ‖ ≤ n})`; predictable scalar multipliers uniformly bounded by 1 and converging
pointwise to zero outside one null set also give ucp convergence to zero without requiring
their products with `θ` to be bounded.
Integrals use `(0,t]`, so the value of a holding at time zero does not affect its gains.

The admissible set is exactly
`Θ = {θ | θ predictable, θ ∈ sIntegrable, gains θ a Q-martingale for every Q ∈ 𝒫ᵉ,ᶠ}`.
Write `G_(t,T)(θ) = gains θ T - gains θ t = ∫_(t,T] θ dS`. For every terminal-measurable,
essentially bounded `b`, every `t ≤ T`, and every `ℱ t`-measurable real initial capital `x`,
the supplied `V b t x` is the essential supremum, in the almost-sure order, of
`E_P[-exp(-α * (x + G_(t,T)(θ) - b)) | ℱ t]` over `θ ∈ Θ`.
It is specified by measurable almost-sure upper-bound and least-upper-bound conditions.
Conditional utility takes values in the extended reals and is the negative of the increasing
limit of the conditional expectations of `min (exp (-α * W)) n`.

The returned object is an adapted real process `C` on `[0,T]` satisfying
`V 0 t x = V B t (x + C t)` almost surely for every `t ≤ T` and every `ℱ t`-measurable `x`.
Quantifying over all initial capitals expresses that `C` is independent of initial capital.

Source: M. Mania and M. Schweizer, "Dynamic exponential utility indifference valuation",
The Annals of Applied Probability 15(3):2113–2143 (2005), Section 1, (1.1)–(1.3),
https://doi.org/10.1214/105051605000000395. -/
def_wanted exponentialUtilityIndifferenceValueProcess (Ω : Type*) [MeasurableSpace Ω]
    (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    [ℱ.IsRightContinuous] [ℱ.IsComplete P]
    (T : ℝ≥0) (S : ℝ≥0 → Ω → Fin d → ℝ)
    (hS : IsSemimartingale Ω d P ℱ S)
    (hStopped : ∀ t ω, S t ω = S (min t T) ω)
    (hLocallyBounded : Locally
      (fun X => ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ t, ‖X t ω‖ ≤ K) ℱ S P)
    (hFiniteEntropy : (finiteEntropyMartingaleMeasures Ω d P ℱ S).Nonempty)
    (sIntegrable : Set (ℝ≥0 → Ω → Fin d → ℝ))
    (gains : (ℝ≥0 → Ω → Fin d → ℝ) → ℝ≥0 → Ω → ℝ)
    (hIntegral : IsStochasticIntegral Ω d P ℱ S sIntegrable gains)
    (α : ℝ) (hα : 0 < α) (B : Ω → ℝ)
    (hBMeasurable : Measurable[ℱ T] B) (hBBounded : MemLp B ⊤ P)
    (V : (Ω → ℝ) → ℝ≥0 → (Ω → ℝ) → Ω → EReal)
    (hV : ∀ b : Ω → ℝ, Measurable[ℱ T] b → MemLp b ⊤ P →
      ∀ t ≤ T, ∀ x : Ω → ℝ, Measurable[ℱ t] x →
        IsDynamicValue Ω d P ℱ (admissibleStrategies Ω d P ℱ S sIntegrable gains)
          gains T t α b x (V b t x)) :
    {C : Set.Iic T → Ω → ℝ //
      ∀ t : Set.Iic T, Measurable[ℱ t] (C t) ∧
        ∀ x : Ω → ℝ, Measurable[ℱ t] x →
          V 0 t x =ᵐ[P] V B t (fun ω => x ω + C t ω)}

end WantedExt.Economics.ExponentialUtilityIndifferenceValueWanted
