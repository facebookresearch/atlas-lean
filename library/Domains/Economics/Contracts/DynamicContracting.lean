/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.Interval.Set.Basic
public import CSLibExt.ComputerScience.StochasticRounding

/-!
# The orthogonalized dynamic contracting model

Eső and Szentes's dynamic contracting environment, in its orthogonalized form.

Over periods `0, …, T` the agent privately learns a type `θ t` in a nondegenerate closed
interval, takes a hidden action `a t` in an open interval, a contractible signal `s t` is drawn,
and a contractible decision `x t` in `ℝⁿ` is made. `Environment` carries that data together with
the source's regularity: the conditional law of `θ t` is given by a cumulative distribution
function `G t` that is continuously differentiable in all its arguments, runs from `0` to `1`
across the interval and has a positive density there; the summary statistic `f t` is continuously
differentiable, and the gross payoff is continuously differentiable in the types and actions for
fixed signals and decisions; and the law of `s t` is a Markov kernel with no point
masses, depending on the current type and action only through `f t`. Continuity and strict
monotonicity of `G t` in the type are then theorems, `G_continuousOn` and `G_strictMonoOn`.

Histories are the source's superscripts: `θ^t` is a function on `Fin (t + 1)`, and `θ^{-1}` is
the empty function on `Fin 0`. A decision rule, for instance, is a family
`x t : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → ℝⁿ`, which is the source's `x_t : E^t × S^t → X_t`.

**Orthogonalized types.** `orth` is `ε t = G t (θ t) (…)`. `typeOf` inverts `G t (·) (…)` on
the interval, given the earlier types, actions and decisions; `orth_typeOf` and `typeOf_orth`
are its two round trips, the second resting on the positive density. The source's `ψ t` takes
`(ε^t, a^{t-1}, x^{t-1})` and no earlier types, because those are themselves recovered
recursively: that composition is `typePath`, the fourth component of `histories`.

**Mechanisms and incentive compatibility.** `DirectMechanism` is the triple of decision rules,
recommended actions and a payment rule; `AgentStrategy` is a report rule and an action rule,
each a function of everything the agent has observed; `truthful` is the strategy that reports
`ε t` and takes the recommended action. `expectedPayoff env mech strat e₀` is `E[u - p]` given the
agent's initial orthogonalized type `e₀`: the integral of the gross payoff less the payment
over the signals, whose law `signalLaw` composes period by period from the environment's signal
kernel, and then over the later orthogonalized types, which are independent and uniform on
`[0, 1]` (`orthLawTail`). The initial type is not integrated out, because the agent knows it
when she contracts.

For a well-formed mechanism (`IsWellFormed`), `IsIncentiveCompatible` says that for *every* initial
type the truthful strategy maximizes that payoff over the strategies the page allows.
`IsAdmissible` asks reports to lie in `E t` whenever the observed orthogonalized types all lie in
`[0, 1]`, actions to lie in `A t`, and both rules to be measurable. The payoff of every admissible
strategy must have a finite positive part (`HasFinitePositivePart`), which excludes an expected
payoff of `+∞`, and the payoffs compared are the integrable ones (`HasIntegrablePayoff`). A
measurable payoff left out of the comparison then has expected value `-∞`. These conditions are
introduced here, not taken from the source: without them a Bochner integral's value on a function it
cannot integrate, which is `0`, could decide the comparison. `IsImplementable` asks for a
payment rule making the mechanism well formed (`IsWellFormed`: decisions and recommended actions in
their sets, all three rules measurable) and incentive compatible.

In the **benchmark case** the principal also observes `ε 1, …, ε T`, so the agent reports only
`ε 0`: `IsBenchmarkStrategy` cuts the strategy set down to those that report truthfully from
period `1` on, and `IsBenchmarkIncentiveCompatible` and `IsBenchmarkImplementable` are the same
definitions over that set.

## References

[P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem* (§2, Environment,
Orthogonalization of information and Revelation principle, pp. 113–115)][eso2017dynamic].
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Economics.DynamicContracting

open MeasureTheory Set
open Cslib.Algorithms.Lean.FloatingPoint.StochasticRounding (seeds)

/-! ### The environment -/

/-- The environment of the orthogonalized dynamic contracting model: `T + 1` periods, decisions
in `ℝ ^ n`, and for each period the type interval `[lo t, hi t]`, the action set `act t`, the
signal set `sig t`, the conditional cumulative distribution function `G t` of the type given
the history, the summary statistic `f t` through which the signal's law depends on the type and
the action, the signal kernel `sigLaw t`, and the agent's gross payoff `grossPayoff` as a
function of the type, action, signal and decision histories.

The fields after the data are the regularity assumptions. The type intervals are
nondegenerate (`lo_lt_hi`); the action sets are open, order-connected and nonempty
(`act_isOpen`, `act_ordConnected`, `act_nonempty`); each `G t` is continuously differentiable
in the period's own type on the type interval (`G_contDiffOn`) and in all of its arguments
jointly on that interval times the history domain (`G_contDiffOn_hist`), has `density t` as its
derivative there (`hasDerivWithinAt_G`) with that density positive (`density_pos`), and runs
from `0` at `lo t` to `1` at `hi t` (`G_lo`, `G_hi`); each summary statistic is continuously
differentiable on the type interval times the action set (`f_contDiffOn`) and the gross payoff
jointly in the types and actions on the products of those sets (`grossPayoff_contDiffOn`); and
each signal law is a Markov kernel (`sigLaw_isMarkovKernel`) with a continuous cumulative
distribution function (`sigLaw_nullSingleton`), carried by the signal set (`sigLaw_sig`), so
that `s t` has a law depending on `(θ t, a t)` only through `f t (θ t) (a t)`.

Continuity and strict monotonicity of `G t` in the type are consequences, not fields:
`G_continuousOn` and `G_strictMonoOn`. `G_contDiffOn_hist` carries the source's continuous
differentiability of `G t` in all of its arguments jointly, on the type interval times the
histories of earlier types, actions and decisions; `G_contDiffOn`, in the period's own type
alone, is what the round trips below use.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Environment, p. 113)][eso2017dynamic]. -/
structure Environment (T n : ℕ) where
  /-- The lower endpoint of the type interval `Θ t`. -/
  lo : Fin (T + 1) → ℝ
  /-- The upper endpoint of the type interval `Θ t`. -/
  hi : Fin (T + 1) → ℝ
  /-- The action set `A t`, an open interval of `ℝ`. -/
  act : Fin (T + 1) → Set ℝ
  /-- The signal set `S t`. -/
  sig : Fin (T + 1) → Set ℝ
  /-- The decision set `X t`, a set of vectors of `ℝ ^ n`. -/
  dec : Fin (T + 1) → Set (Fin n → ℝ)
  /-- The conditional cumulative distribution function `G t (θ t ∣ θ^{t-1}, a^{t-1}, x^{t-1})`
  of the period's type given the earlier types, actions and decisions. -/
  G : (t : Fin (T + 1)) → ℝ → (Fin t.val → ℝ) → (Fin t.val → ℝ) → (Fin t.val → Fin n → ℝ) → ℝ
  /-- The summary statistic `f t`, through which the signal's law depends on the type and the
  action. -/
  f : Fin (T + 1) → ℝ → ℝ → ℝ
  /-- The law of the signal `s t` given the value `f t (θ t) (a t)` of the summary statistic,
  as a kernel, so that it is measurable in that value. -/
  sigLaw : Fin (T + 1) → ProbabilityTheory.Kernel ℝ ℝ
  /-- The density `g t` of the type in the period's own type. -/
  density : (t : Fin (T + 1)) → ℝ →
    (Fin t.val → ℝ) → (Fin t.val → ℝ) → (Fin t.val → Fin n → ℝ) → ℝ
  /-- The agent's gross payoff `ũ (θ^T, a^T, s^T, x^T)`, before the payment. -/
  grossPayoff : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) →
    (Fin (T + 1) → Fin n → ℝ) → ℝ
  /-- Each type interval is nondegenerate. -/
  lo_lt_hi : ∀ t, lo t < hi t
  /-- Each action set is open. -/
  act_isOpen : ∀ t, IsOpen (act t)
  /-- Each action set is an interval. -/
  act_ordConnected : ∀ t, (act t).OrdConnected
  /-- Each action set is nonempty. -/
  act_nonempty : ∀ t, (act t).Nonempty
  /-- Each `G t` is continuously differentiable in the period's own type, on the type
  interval, for every history. -/
  G_contDiffOn : ∀ t h₁ h₂ h₃,
    ContDiffOn ℝ 1 (fun θ => G t θ h₁ h₂ h₃) (Icc (lo t) (hi t))
  /-- Each `G t` is continuously differentiable in all of its arguments jointly, on the type
  interval times the histories of earlier types, actions and decisions. -/
  G_contDiffOn_hist : ∀ t : Fin (T + 1), ContDiffOn ℝ 1
    (fun p : ℝ × (Fin t.val → ℝ) × (Fin t.val → ℝ) × (Fin t.val → Fin n → ℝ) =>
      G t p.1 p.2.1 p.2.2.1 p.2.2.2)
    (Icc (lo t) (hi t) ×ˢ
      ((univ.pi fun i : Fin t.val =>
          Icc (lo (Fin.castLE t.isLt.le i)) (hi (Fin.castLE t.isLt.le i))) ×ˢ
        ((univ.pi fun i : Fin t.val => act (Fin.castLE t.isLt.le i)) ×ˢ
          (univ.pi fun i : Fin t.val => dec (Fin.castLE t.isLt.le i)))))
  /-- `density t` is the derivative of `G t` in the period's own type, on the type interval. -/
  hasDerivWithinAt_G : ∀ t θ h₁ h₂ h₃, θ ∈ Icc (lo t) (hi t) →
    HasDerivWithinAt (fun θ' => G t θ' h₁ h₂ h₃) (density t θ h₁ h₂ h₃)
      (Icc (lo t) (hi t)) θ
  /-- The density is positive on the type interval. -/
  density_pos : ∀ t θ h₁ h₂ h₃, θ ∈ Icc (lo t) (hi t) → 0 < density t θ h₁ h₂ h₃
  /-- Each `G t` vanishes at the lower endpoint. -/
  G_lo : ∀ t h₁ h₂ h₃, G t (lo t) h₁ h₂ h₃ = 0
  /-- Each `G t` is one at the upper endpoint. -/
  G_hi : ∀ t h₁ h₂ h₃, G t (hi t) h₁ h₂ h₃ = 1
  /-- Each summary statistic is continuously differentiable on the type interval times the
  action set. -/
  f_contDiffOn : ∀ t, ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f t p.1 p.2)
    (Icc (lo t) (hi t) ×ˢ act t)
  /-- The gross payoff is continuously differentiable in the types and the actions, jointly,
  on the product of the type intervals and the action sets. -/
  grossPayoff_contDiffOn : ∀ s x, ContDiffOn ℝ 1
    (fun p : (Fin (T + 1) → ℝ) × (Fin (T + 1) → ℝ) => grossPayoff p.1 p.2 s x)
    ((univ.pi fun t => Icc (lo t) (hi t)) ×ˢ (univ.pi act))
  /-- Each signal kernel is a Markov kernel, so every signal law is a probability measure. -/
  sigLaw_isMarkovKernel : ∀ t, ProbabilityTheory.IsMarkovKernel (sigLaw t)
  /-- Each signal law has a continuous cumulative distribution function: every singleton is
  null, so the signal has no point masses. -/
  sigLaw_nullSingleton : ∀ t y, NullSingletonClass (sigLaw t y)
  /-- Each signal law is carried by the signal set. -/
  sigLaw_sig : ∀ t y, sigLaw t y (sig t)ᶜ = 0

variable {T n : ℕ}

/-- Each `G t` is continuous in the period's own type, from continuous differentiability.

Source: derived here. -/
theorem Environment.G_continuousOn (env : Environment T n) (t : Fin (T + 1))
    (h₁ h₂ : Fin t.val → ℝ) (h₃ : Fin t.val → Fin n → ℝ) :
    ContinuousOn (fun θ => env.G t θ h₁ h₂ h₃) (Icc (env.lo t) (env.hi t)) := by
  exact (env.G_contDiffOn t h₁ h₂ h₃).continuousOn

/-- Each `G t` is strictly increasing in the period's own type, because its density is
positive there.

Source: derived here. -/
theorem Environment.G_strictMonoOn (env : Environment T n) (t : Fin (T + 1))
    (h₁ h₂ : Fin t.val → ℝ) (h₃ : Fin t.val → Fin n → ℝ) :
    StrictMonoOn (fun θ => env.G t θ h₁ h₂ h₃) (Icc (env.lo t) (env.hi t)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (env.G_continuousOn t h₁ h₂ h₃) ?_
  intro θ hθ
  have hmem : θ ∈ Icc (env.lo t) (env.hi t) := interior_subset hθ
  have hnhds : Icc (env.lo t) (env.hi t) ∈ nhds θ := by
    rw [mem_nhds_iff]
    exact ⟨interior (Icc (env.lo t) (env.hi t)), interior_subset, isOpen_interior, hθ⟩
  rw [((env.hasDerivWithinAt_G t θ h₁ h₂ h₃ hmem).hasDerivAt hnhds).deriv]
  exact env.density_pos t θ h₁ h₂ h₃ hmem

/-- The type interval `Θ t = [lo t, hi t]`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Environment, p. 113)][eso2017dynamic]. -/
def Environment.types (env : Environment T n) (t : Fin (T + 1)) : Set ℝ :=
  Icc (env.lo t) (env.hi t)

/-! ### Orthogonalized types -/

/-- The orthogonalized type `ε t = G t (θ t ∣ θ^{t-1}, a^{t-1}, x^{t-1})`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Orthogonalization of information, p. 114)][eso2017dynamic]. -/
def Environment.orth (env : Environment T n) (t : Fin (T + 1)) (θ : ℝ)
    (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ) (xpast : Fin t.val → Fin n → ℝ) : ℝ :=
  env.G t θ θpast apast xpast

/-- Every value in `[0, 1]` is taken by `G t (· ∣ …)` on the type interval: the cumulative
distribution function is continuous and runs from `0` to `1`.

Source: derived here. -/
theorem Environment.exists_orth_eq (env : Environment T n) (t : Fin (T + 1))
    (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ) (xpast : Fin t.val → Fin n → ℝ)
    {e : ℝ} (he : e ∈ unitInterval) :
    ∃ θ ∈ env.types t, env.orth t θ θpast apast xpast = e := by
  have hsub : Icc (0 : ℝ) 1 ⊆
      (fun θ => env.G t θ θpast apast xpast) '' Icc (env.lo t) (env.hi t) := by
    have h := intermediate_value_Icc (le_of_lt (env.lo_lt_hi t))
      (env.G_continuousOn t θpast apast xpast)
    rwa [env.G_lo t θpast apast xpast, env.G_hi t θpast apast xpast] at h
  obtain ⟨θ, hθ, hval⟩ := hsub he
  exact ⟨θ, hθ, hval⟩

open Classical in
/-- The type whose orthogonalized value is `e`, given the earlier types, actions and
decisions: the inverse of `G t (· ∣ …)` on the type interval. Off the orthogonalized interval
it is the lower endpoint, so the map is total. The source's `ψ t` takes the orthogonalized
types and no earlier types; that composition is `typePath`, which supplies the earlier types
recursively.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Orthogonalization of information, p. 114)][eso2017dynamic]. -/
noncomputable def Environment.typeOf (env : Environment T n) (t : Fin (T + 1)) (e : ℝ)
    (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ) (xpast : Fin t.val → Fin n → ℝ) : ℝ :=
  if h : ∃ θ ∈ env.types t, env.orth t θ θpast apast xpast = e then h.choose else env.lo t

/-- The recovered type lands in the type interval.

Source: derived here. -/
theorem Environment.typeOf_mem (env : Environment T n) (t : Fin (T + 1)) (e : ℝ)
    (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ) (xpast : Fin t.val → Fin n → ℝ) :
    env.typeOf t e θpast apast xpast ∈ env.types t := by
  unfold Environment.typeOf
  split
  · rename_i h
    exact h.choose_spec.1
  · exact left_mem_Icc.mpr (le_of_lt (env.lo_lt_hi t))

/-- The recovered type inverts the orthogonalization on `[0, 1]`.

Source: derived here. -/
theorem Environment.orth_typeOf (env : Environment T n) (t : Fin (T + 1)) {e : ℝ}
    (he : e ∈ unitInterval) (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ)
    (xpast : Fin t.val → Fin n → ℝ) :
    env.orth t (env.typeOf t e θpast apast xpast) θpast apast xpast = e := by
  have hex := env.exists_orth_eq t θpast apast xpast he
  unfold Environment.typeOf
  split
  · rename_i h
    exact h.choose_spec.2
  · rename_i h
    exact absurd hex h

/-- The orthogonalization inverts the recovery on the type interval: strict monotonicity,
which the positive density gives, makes the type with a given orthogonalized value unique.

Source: derived here. -/
theorem Environment.typeOf_orth (env : Environment T n) (t : Fin (T + 1)) {θ : ℝ}
    (hθ : θ ∈ env.types t) (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ)
    (xpast : Fin t.val → Fin n → ℝ) :
    env.typeOf t (env.orth t θ θpast apast xpast) θpast apast xpast = θ := by
  have hex : ∃ θ' ∈ env.types t, env.orth t θ' θpast apast xpast =
      env.orth t θ θpast apast xpast := ⟨θ, hθ, rfl⟩
  unfold Environment.typeOf
  split
  · rename_i h
    exact (env.G_strictMonoOn t θpast apast xpast).injOn h.choose_spec.1 hθ h.choose_spec.2
  · rename_i h
    exact absurd hex h

/-! ### Direct mechanisms and agent strategies -/

/-- A **direct mechanism** `(x^T, a^T, p)` has decision, recommendation and payment rules.
For a well-formed mechanism on in-range histories these have the intended types
`x t : E^t × S^t → X t`, `a t : E^t × S^{t-1} → A t` and `p : E^T × S^T → ℝ`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
structure DirectMechanism (T n : ℕ) where
  /-- The decision rule of period `t`, a function of the reports and signals through `t`. -/
  decision : (t : Fin (T + 1)) → (Fin (t.val + 1) → ℝ) → (Fin (t.val + 1) → ℝ) → (Fin n → ℝ)
  /-- The recommended action of period `t`, a function of the reports through `t` and the
  signals through `t - 1`. -/
  action : (t : Fin (T + 1)) → (Fin (t.val + 1) → ℝ) → (Fin t.val → ℝ) → ℝ
  /-- The payment rule, a function of all reports and signals. -/
  payment : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ

/-- An **agent strategy** specifies a report and an action in each period as functions of the
orthogonalized types through `t` and signals through `t - 1`. For an admissible strategy on
in-range histories the report lies in `E t` and the action in `A t`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
structure AgentStrategy (T : ℕ) where
  /-- The report of period `t`. -/
  report : (t : Fin (T + 1)) → (Fin (t.val + 1) → ℝ) → (Fin t.val → ℝ) → ℝ
  /-- The action of period `t`. -/
  action : (t : Fin (T + 1)) → (Fin (t.val + 1) → ℝ) → (Fin t.val → ℝ) → ℝ

/-- The **truthful strategy**: report the period's orthogonalized type and take the
mechanism's recommended action.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
def truthful (mech : DirectMechanism T n) : AgentStrategy T where
  report := fun t e _ => e (Fin.last t.val)
  action := fun t e s => mech.action t e s

/-! ### The histories a strategy generates -/

/-- The reports, actions, decisions and types of the first `k` periods, as functions of the
orthogonalized types `e` and of the signals of those periods.

Everything is determined by `e` and the signals: the report and the action of period `t` are
what the strategy prescribes, the decision is what the mechanism prescribes, and the type is
`typeOf t` applied to `e t` and to the earlier types, actions and decisions — the composition
the source describes when it writes `θ t = ψ t (ε^t, a^{t-1}, x^{t-1})`, where its `ψ t` takes
the orthogonalized types alone and this recursion supplies the earlier types.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Orthogonalization of information and Revelation principle, pp. 114–115)][eso2017dynamic]. -/
noncomputable def Environment.histories (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e : Fin (T + 1) → ℝ) :
    (k : ℕ) → (Fin k → ℝ) →
      (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin n → ℝ) × (Fin k → ℝ)
  | 0, _ => (Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0)
  | (k + 1), s =>
    let past := env.histories mech strat e k (fun i => s i.castSucc)
    if h : k < T + 1 then
      let t : Fin (T + 1) := ⟨k, h⟩
      let ePast : Fin (t.val + 1) → ℝ := fun i => e ⟨i.val, by omega⟩
      let sPast : Fin t.val → ℝ := fun i => s i.castSucc
      let r := strat.report t ePast sPast
      let α := strat.action t ePast sPast
      let θ := env.typeOf t (e t) past.2.2.2 past.2.1 past.2.2.1
      let rFull : Fin (t.val + 1) → ℝ := Fin.snoc past.1 r
      let sFull : Fin (t.val + 1) → ℝ := s
      let xNew := mech.decision t rFull sFull
      (Fin.snoc past.1 r, Fin.snoc past.2.1 α, Fin.snoc past.2.2.1 xNew,
        Fin.snoc past.2.2.2 θ)
    else
      (Fin.snoc past.1 0, Fin.snoc past.2.1 0, Fin.snoc past.2.2.1 0, Fin.snoc past.2.2.2 0)

/-- The reports of a whole play.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
noncomputable def Environment.reportPath (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e s : Fin (T + 1) → ℝ) : Fin (T + 1) → ℝ :=
  (env.histories mech strat e (T + 1) s).1

/-- The actions of a whole play.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
noncomputable def Environment.actionPath (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e s : Fin (T + 1) → ℝ) : Fin (T + 1) → ℝ :=
  (env.histories mech strat e (T + 1) s).2.1

/-- The decisions of a whole play.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
noncomputable def Environment.decisionPath (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e s : Fin (T + 1) → ℝ) : Fin (T + 1) → Fin n → ℝ :=
  (env.histories mech strat e (T + 1) s).2.2.1

/-- The types of a whole play: the source's `ψ^T (ε^T, a^{T-1}, x^{T-1})`, the composition in
which each period's type is recovered from the orthogonalized types and the earlier actions
and decisions.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
noncomputable def Environment.typePath (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e s : Fin (T + 1) → ℝ) : Fin (T + 1) → ℝ :=
  (env.histories mech strat e (T + 1) s).2.2.2

/-! ### The law of the signals, and the expected payoff -/

/-- For a well-formed mechanism, an admissible strategy and in-range type histories, this is
the law of the signals of the first `k` periods within the horizon. In each period the signal
is drawn from `sigLaw t` at the value `f t (θ t) (a t)` of the summary statistic, using the
type and action produced by play so far.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Environment, p. 113)][eso2017dynamic]. -/
noncomputable def Environment.signalLaw (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e : Fin (T + 1) → ℝ) : (k : ℕ) → Measure (Fin k → ℝ)
  | 0 => Measure.dirac Fin.elim0
  | (k + 1) =>
    (env.signalLaw mech strat e k).bind fun s =>
      if h : k < T + 1 then
        let t : Fin (T + 1) := ⟨k, h⟩
        let past := env.histories mech strat e k s
        let ePast : Fin (t.val + 1) → ℝ := fun i => e ⟨i.val, by omega⟩
        let α := strat.action t ePast s
        let θ := env.typeOf t (e t) past.2.2.2 past.2.1 past.2.2.1
        (env.sigLaw t (env.f t θ α)).map (Fin.snoc s)
      else Measure.dirac (Fin.snoc s 0)

/-- The law of the orthogonalized types: they are independent and uniform on `[0, 1]`, so
their joint law is the product of the uniform laws.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Orthogonalization of information, p. 114)][eso2017dynamic]. -/
noncomputable abbrev orthLaw (T : ℕ) : Measure (Fin (T + 1) → ℝ) := seeds (T + 1)

/-- The orthogonalized types of periods `1, …, T`, whose joint law is again a product of
uniforms: the initial type is held fixed, because the agent knows it when she contracts.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Orthogonalization of information, p. 114)][eso2017dynamic]. -/
noncomputable abbrev orthLawTail (T : ℕ) : Measure (Fin T → ℝ) := seeds T

/-- For a well-formed mechanism and an admissible strategy on in-range histories, assuming
`HasIntegrablePayoff`, the agent's **expected payoff** `E[u - p]` given initial orthogonalized
type `e₀` is the gross payoff less the payment, integrated over the signals, then over the
later orthogonalized types. The agent knows the initial type when contracting, so it is not
integrated out.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115, and the payoff (2), p. 116)][eso2017dynamic]. -/
noncomputable def Environment.expectedPayoff (env : Environment T n)
    (mech : DirectMechanism T n) (strat : AgentStrategy T) (e₀ : ℝ) : ℝ :=
  ∫ e', (∫ s, (env.grossPayoff (env.typePath mech strat (Fin.cons e₀ e') s)
        (env.actionPath mech strat (Fin.cons e₀ e') s) s
        (env.decisionPath mech strat (Fin.cons e₀ e') s) -
      mech.payment (env.reportPath mech strat (Fin.cons e₀ e') s) s)
    ∂(env.signalLaw mech strat (Fin.cons e₀ e') (T + 1))) ∂(orthLawTail T)

/-! ### Which mechanisms and strategies the definitions range over -/

/-- A direct mechanism is **well formed** for an environment when its decisions and recommended
actions land in the environment's decision and action sets, and its three rules are measurable.
The page's rules have those ranges by construction. Measurability of the rules does not ensure
payoff integrability; `HasIntegrablePayoff` is a separate requirement.

Source: ranges from [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]; the measurability is introduced here. -/
structure Environment.IsWellFormed (env : Environment T n) (mech : DirectMechanism T n) :
    Prop where
  /-- Decisions land in the period's decision set. -/
  decision_mem : ∀ t r s, mech.decision t r s ∈ env.dec t
  /-- Recommended actions land in the period's action set. -/
  action_mem : ∀ t r s, mech.action t r s ∈ env.act t
  /-- The decision rules are measurable. -/
  decision_measurable : ∀ t, Measurable fun q : (Fin (t.val + 1) → ℝ) × (Fin (t.val + 1) → ℝ) =>
    mech.decision t q.1 q.2
  /-- The recommended actions are measurable. -/
  action_measurable : ∀ t, Measurable fun q : (Fin (t.val + 1) → ℝ) × (Fin t.val → ℝ) =>
    mech.action t q.1 q.2
  /-- The payment rule is measurable. -/
  payment_measurable : Measurable fun q : (Fin (T + 1) → ℝ) × (Fin (T + 1) → ℝ) =>
    mech.payment q.1 q.2

/-- A strategy is **admissible** when its reports lie in the orthogonalized type interval whenever
the observed orthogonalized types all do, its actions lie in the environment's action sets, and
both rules are measurable. The page's strategies report in `E t` and act in `A t`. Measurability
of the rules does not ensure payoff integrability;
`HasIntegrablePayoff` is a separate requirement.

Source: ranges from [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]; the measurability is introduced here. -/
structure Environment.IsAdmissible (env : Environment T n) (strat : AgentStrategy T) :
    Prop where
  /-- Reports lie in `E t = [0, 1]` whenever the orthogonalized types the agent has observed
  do. No restriction is put on the range of the reports off that domain, so reporting one's own
  type is admissible. -/
  report_mem : ∀ t e s, (∀ i, e i ∈ unitInterval) → strat.report t e s ∈ unitInterval
  /-- Actions lie in the period's action set. -/
  action_mem : ∀ t e s, strat.action t e s ∈ env.act t
  /-- The report rules are measurable. -/
  report_measurable : ∀ t, Measurable fun q : (Fin (t.val + 1) → ℝ) × (Fin t.val → ℝ) =>
    strat.report t q.1 q.2
  /-- The action rules are measurable. -/
  action_measurable : ∀ t, Measurable fun q : (Fin (t.val + 1) → ℝ) × (Fin t.val → ℝ) =>
    strat.action t q.1 q.2

/-- The payoff of a strategy is **integrable** at an initial type when the payoff is integrable
over signals for almost every later type profile and the resulting integral is integrable over
those profiles. A Bochner integral of a function it cannot integrate is `0`, so without this a
deviation that no play improves on could still beat truth-telling on paper. Strategies failing
it are not compared by their integral; `HasFinitePositivePart` excludes that they earn `+∞`.

Source: introduced here. -/
structure Environment.HasIntegrablePayoff (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e₀ : ℝ) : Prop where
  /-- For almost every profile of later types, the payoff is integrable over the signals. -/
  inner : ∀ᵐ e' : Fin T → ℝ ∂(orthLawTail T), Integrable
    (fun s => env.grossPayoff (env.typePath mech strat (Fin.cons e₀ e') s)
        (env.actionPath mech strat (Fin.cons e₀ e') s) s
        (env.decisionPath mech strat (Fin.cons e₀ e') s) -
      mech.payment (env.reportPath mech strat (Fin.cons e₀ e') s) s)
    (env.signalLaw mech strat (Fin.cons e₀ e') (T + 1))
  /-- The resulting function of the later types is integrable. -/
  outer : Integrable
    (fun e' : Fin T → ℝ => ∫ s, (env.grossPayoff (env.typePath mech strat (Fin.cons e₀ e') s)
          (env.actionPath mech strat (Fin.cons e₀ e') s) s
          (env.decisionPath mech strat (Fin.cons e₀ e') s) -
        mech.payment (env.reportPath mech strat (Fin.cons e₀ e') s) s)
      ∂(env.signalLaw mech strat (Fin.cons e₀ e') (T + 1))) (orthLawTail T)

/-- The payoff of a strategy has a **finite positive part** at an initial type when
`E[(u - p)⁺] < ∞`, over the signals and then over the later types. The expected payoff of a
measurable payoff then has a value below `∞`: the number `expectedPayoff` when the payoff is
integrable (`HasIntegrablePayoff`), and `-∞` when its negative part has infinite expectation.

Source: introduced here. -/
def Environment.HasFinitePositivePart (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e₀ : ℝ) : Prop :=
  ∫⁻ e', (∫⁻ s, ENNReal.ofReal
      (env.grossPayoff (env.typePath mech strat (Fin.cons e₀ e') s)
          (env.actionPath mech strat (Fin.cons e₀ e') s) s
          (env.decisionPath mech strat (Fin.cons e₀ e') s) -
        mech.payment (env.reportPath mech strat (Fin.cons e₀ e') s) s)
    ∂(env.signalLaw mech strat (Fin.cons e₀ e') (T + 1))) ∂(orthLawTail T) ≠ ⊤

/-! ### Incentive compatibility and implementability -/

/-- A well-formed direct mechanism is **incentive compatible** when, for every initial
orthogonalized type, the truthful strategy's own payoff is integrable, the payoff of every
admissible strategy has a finite positive part, and truth-telling maximizes the agent's expected
payoff among the admissible strategies whose payoff is integrable.

The bound on the positive part excludes an expected payoff of `+∞` and one that is undefined
because both its parts are infinite. An admissible strategy whose payoff is measurable but not
integrable then has expected payoff `-∞`, so truth-telling beats it. A payoff failing
`HasIntegrablePayoff` is not compared by `expectedPayoff`. The truthful side's integrability is part
of the definition, not a hypothesis: otherwise its payoff could be the value a Bochner integral
gives a function it cannot integrate, and beat a deviation that is better on the page.

The definition itself does not require `IsWellFormed`. Without it a recommended action can lie
outside the action sets, and the truthful strategy need not be one of the admissible strategies.

The quantifier is over each initial type separately, as the page requires: the agent knows
`ε 0` when she contracts.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]; the restriction to admissible strategies,
the bound on the positive part and the integrability of the compared payoffs are introduced
here. -/
def Environment.IsIncentiveCompatible (env : Environment T n) (mech : DirectMechanism T n) :
    Prop :=
  ∀ e₀ ∈ unitInterval,
    env.HasIntegrablePayoff mech (truthful mech) e₀ ∧
      ∀ strat : AgentStrategy T, env.IsAdmissible strat →
        env.HasFinitePositivePart mech strat e₀ ∧
          (env.HasIntegrablePayoff mech strat e₀ →
            env.expectedPayoff mech strat e₀ ≤ env.expectedPayoff mech (truthful mech) e₀)

/-- A decision–action rule is **implementable** when some payment rule makes it incentive
compatible, with the resulting mechanism well formed.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
def Environment.IsImplementable (env : Environment T n) (mech : DirectMechanism T n) : Prop :=
  ∃ p : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ,
    env.IsWellFormed { mech with payment := p } ∧
      env.IsIncentiveCompatible { mech with payment := p }

/-! ### The benchmark case -/

/-- A strategy belongs to the **benchmark** strategy set when it reports truthfully from period
`1` on: the principal observes `ε 1, …, ε T`, so the agent reports only `ε 0`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
def IsBenchmarkStrategy (strat : AgentStrategy T) : Prop :=
  ∀ (t : Fin (T + 1)), t.val ≠ 0 →
    ∀ (e : Fin (t.val + 1) → ℝ) (s : Fin t.val → ℝ),
      strat.report t e s = e (Fin.last t.val)

/-- **Incentive compatibility in the benchmark case** of a well-formed mechanism: the same
conditions, the bound on the positive part included, and the same comparison over the benchmark
strategies only.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
def Environment.IsBenchmarkIncentiveCompatible (env : Environment T n)
    (mech : DirectMechanism T n) : Prop :=
  ∀ e₀ ∈ unitInterval,
    env.HasIntegrablePayoff mech (truthful mech) e₀ ∧
      ∀ strat : AgentStrategy T, IsBenchmarkStrategy strat →
        env.IsAdmissible strat → env.HasFinitePositivePart mech strat e₀ ∧
          (env.HasIntegrablePayoff mech strat e₀ →
            env.expectedPayoff mech strat e₀ ≤ env.expectedPayoff mech (truthful mech) e₀)

/-- **Implementability in the benchmark case.**

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
def Environment.IsBenchmarkImplementable (env : Environment T n) (mech : DirectMechanism T n) :
    Prop :=
  ∃ p : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ,
    env.IsWellFormed { mech with payment := p } ∧
      env.IsBenchmarkIncentiveCompatible { mech with payment := p }

/-- The truthful strategy is a benchmark strategy, so the benchmark strategy set is nonempty
and contains the one the definitions compare against.

Source: derived here. -/
theorem isBenchmarkStrategy_truthful (mech : DirectMechanism T n) :
    IsBenchmarkStrategy (truthful mech) := fun _ _ _ _ => rfl

/-- Incentive compatibility implies its benchmark form: the benchmark strategies are a subset
of all strategies.

Source: derived here. -/
theorem Environment.IsIncentiveCompatible.benchmark {env : Environment T n}
    {mech : DirectMechanism T n} (h : env.IsIncentiveCompatible mech) :
    env.IsBenchmarkIncentiveCompatible mech :=
  fun e₀ he₀ => ⟨(h e₀ he₀).1, fun strat _ hadm => (h e₀ he₀).2 strat hadm⟩

/-- Implementability implies its benchmark form.

Source: derived here. -/
theorem Environment.IsImplementable.benchmark {env : Environment T n}
    {mech : DirectMechanism T n} (h : env.IsImplementable mech) :
    env.IsBenchmarkImplementable mech := by
  obtain ⟨p, hwf, hp⟩ := h
  exact ⟨p, hwf, hp.benchmark⟩

end Domains.Economics.DynamicContracting
