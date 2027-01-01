/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.ProjIcc
public import MathlibExt.GameTheory.DominantStrategy
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Two-agent mechanisms with efficient renegotiation

Both agents observe the same state before sending messages. The mechanism sees only the
messages. Renegotiation fixes the sum of the two utilities at the state's surplus, but the
prescribed decision can affect how the agents divide it. Agents one and two have indices
`0` and `1` in `Fin 2`.

`Environment.Implementable` asks for equilibrium payoffs, whereas `Environment.GeneratedBy`
uses the state derivatives along a measurable decision rule. The latter does not constrain
the initial utility levels. Single crossing and Condition ± are separate properties, not
assumptions on every environment.

## References

* ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, statement and Sources.
  Its attribution is [I. Segal and M. D. Whinston, *The Mirrlees Approach to Mechanism Design
  with Renegotiation (with Applications to Hold-up and Risk Sharing)* (Econometrica 70(1),
  2002, §2, model, (1), Definition 1, SCP and
  Condition ±)][segal2002mirrlees] (not read; unverified).
-/

@[expose] public section

open MeasureTheory Set MathlibExt.GameTheory

namespace Domains.Economics.MechanismDesign.Renegotiation

universe u v

/-- On a compact metric decision space `X` with its Borel sets and a common real state
interval `[a,b]`, each agent's utility before transfers is continuous in the decision. Its
state derivative is continuous on the product. Derivatives are taken within the interval,
so only one-sided derivatives are required at its endpoints. On a singleton interval the
derivative witness need not be unique. At every decision the two utilities sum to the same
state-dependent surplus.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, opening paragraph. -/
structure Environment (X : Type u) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (a b : ℝ) where
  /-- The lower endpoint is a state. -/
  ordered : a ≤ b
  /-- The two utilities after renegotiation, excluding transfers. -/
  utility : Fin 2 → X → Icc a b → ℝ
  /-- The two partial derivatives with respect to the state. -/
  marginal : Fin 2 → X × Icc a b → ℝ
  /-- Total surplus in each state. -/
  surplus : Icc a b → ℝ
  /-- Continuity at a fixed state. -/
  continuous_utility : ∀ i θ, Continuous fun x => utility i x θ
  /-- The extension off the interval is immaterial to the derivative within it. -/
  hasDeriv : ∀ i x (θ : Icc a b), HasDerivWithinAt (IccExtend ordered (utility i x))
    (marginal i (x, θ)) (Icc a b) θ
  /-- Joint continuity of each partial derivative. -/
  continuous_marginal : ∀ i, Continuous (marginal i)
  /-- Efficiency after renegotiation. -/
  efficient : ∀ x θ, utility 0 x θ + utility 1 x θ = surplus θ

/-- A message type for each of the two agents, a decision in `X` and two real transfers
at each message profile. Transfers must cancel even off the equilibrium path.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, opening paragraph. -/
structure Mechanism (X : Type u) where
  /-- Messages available to each agent. -/
  Message : Fin 2 → Type v
  /-- The prescribed decision. -/
  decision : (∀ i, Message i) → X
  /-- The amount received by each agent. -/
  transfer : (∀ i, Message i) → Fin 2 → ℝ
  /-- Pointwise budget balance. -/
  balanced : ∀ m, transfer m 0 + transfer m 1 = 0

variable {X : Type u} {a b : ℝ}

/-- In an option mechanism for `i`, the other agent has exactly one message.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, option mechanisms. -/
def Mechanism.IsOptionFor (M : Mechanism X) (i : Fin 2) : Prop :=
  ∀ j, j ≠ i → Nonempty (Unique (M.Message j))

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Agent `i` receives the utility of the prescribed decision in state `θ` plus the
transfer to `i` at the same message profile `m`.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, payoff formula. -/
noncomputable def Mechanism.payoff (M : Mechanism X) (E : Environment X a b) (θ : Icc a b)
    (i : Fin 2) (m : ∀ j, M.Message j) : ℝ :=
  E.utility i (M.decision m) θ + M.transfer m i

/-- `M` implements the pair of utilities `U` if in each commonly observed state there is a
pure Nash equilibrium of the message game giving both agents their specified utilities.
The equilibrium can depend on the state, and need not be unique.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, implementability. -/
def Mechanism.Implements (M : Mechanism X) (E : Environment X a b)
    (U : Icc a b → Fin 2 → ℝ) : Prop :=
  ∀ θ, ∃ m, DominantStrategy.IsNash (M.payoff E θ) m ∧ ∀ i, U θ i = M.payoff E θ i m

/-- A utility mapping is implementable if the same mechanism realizes it in every state
via pure Nash play. Messages may have different types for the
two agents. Their universe is independent of the decision space's universe.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, opening paragraph. -/
def Environment.Implementable (E : Environment X a b) (U : Icc a b → Fin 2 → ℝ) : Prop :=
  ∃ M : Mechanism.{u, v} X, M.Implements E U

/-- An implementable pair of utilities exhausts surplus in each state.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, final sentence;
derived here from efficiency and budget balance. -/
theorem Environment.Implementable.sum_eq_surplus {E : Environment X a b}
    {U : Icc a b → Fin 2 → ℝ} (h : E.Implementable U) (θ : Icc a b) :
    U θ 0 + U θ 1 = E.surplus θ := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨m, -, hm⟩ := hM θ
  rw [hm 0, hm 1, Mechanism.payoff, Mechanism.payoff, add_add_add_comm, M.balanced, add_zero,
    E.efficient]

namespace Environment

variable (E : Environment X a b)

/-- The state derivative for agent `i` evaluated along the rule `x`, extended constantly
past each endpoint for use in real interval integrals.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, first display. -/
noncomputable def marginalAlong (x : Icc a b → X) (i : Fin 2) : ℝ → ℝ :=
  IccExtend E.ordered fun s => E.marginal i (x s, s)

/-- For a measurable rule the state derivative along it is Lebesgue integrable from `a` to
any state `θ`. The rule itself need not be continuous.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, final sentence;
derived here by bounding the continuous marginal on the compact product. -/
theorem intervalIntegrable_marginalAlong {x : Icc a b → X} (hx : Measurable x)
    (i : Fin 2) (θ : Icc a b) : IntervalIntegrable (E.marginalAlong x i) volume a θ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (E.continuous_marginal i).continuousOn
  have hm : Measurable (E.marginalAlong x i) :=
    ((E.continuous_marginal i).measurable.comp (hx.prodMk measurable_id)).comp
      (continuous_projIcc (h := E.ordered)).measurable
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le θ.property.1).2
  apply Measure.integrableOn_of_bounded (M := C) isCompact_Icc.measure_lt_top.ne
    hm.aestronglyMeasurable
  exact ae_of_all _ fun s => hC (x (projIcc a b E.ordered s), projIcc a b E.ordered s) (mem_univ _)

/-- A measurable decision rule `x` generates `U` when the change from the lower endpoint
in each agent's utility equals the integral of that agent's state derivative along `x`.
No budget condition is imposed on the two initial utilities.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, first display. -/
def GeneratedBy (U : Icc a b → Fin 2 → ℝ) (x : Icc a b → X) : Prop :=
  Measurable x ∧ ∀ i θ, U θ i = U ⟨a, left_mem_Icc.mpr E.ordered⟩ i +
    ∫ s in a..(θ : ℝ), E.marginalAlong x i s

/-- For decisions in a compact subset of the real line, agent `i` has single crossing if
at each state the agent's state derivative is strictly increasing in the decision.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, SCP. -/
def SingleCrossing {S : Set ℝ} [CompactSpace S] (F : Environment S a b) (i : Fin 2) : Prop :=
  ∀ θ, StrictMono fun x : S => F.marginal i (x, θ)

/-- Condition ±: two fixed decisions attain the minimum and maximum of the first agent's
state derivative simultaneously at every state.

Source: ATLAS roadmap, *Mechanisms followed by efficient renegotiation*, second display. -/
def ConditionPM : Prop :=
  ∃ lo hi : X, ∀ x θ, E.marginal 0 (lo, θ) ≤ E.marginal 0 (x, θ) ∧
    E.marginal 0 (x, θ) ≤ E.marginal 0 (hi, θ)

end Environment

end Domains.Economics.MechanismDesign.Renegotiation
