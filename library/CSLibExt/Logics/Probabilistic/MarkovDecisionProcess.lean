/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Logic.Relation
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Markov decision processes

A Markov decision process has finite types of states and actions, an initial state, a set of
atomic propositions labelling each state, and, at each state and action, either no transition
(the action is disabled) or a probability mass function on successor states; every state has an
enabled action. This file defines its histories, which record the first state and every action
and successor of a legal finite path; the adversaries, which assign to each history a law on
actions charging only actions enabled at its last state; deterministic and memoryless
adversaries; infinite paths, their encoding by previous actions and current states, and the
σ-algebra that history cylinders generate on them; the probability of a history under an
adversary; and reward structures.

## References

* [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
  probabilistic systems* (§3, Definitions 4, 5, 7 and 8)][forejt2011automated] (not read;
  unverified)
-/

public section

open Set
open scoped ENNReal NNReal

namespace Cslib.Probabilistic.MarkovDecisionProcessWanted

/-- A Markov decision process has finite state and action sets, an initial state, and a set of
labels at each state. Each state/action pair either is disabled or specifies a probability
distribution on successor states; every state has an enabled action. -/
structure MDP (S A AP : Type*) [Fintype S] [Fintype A] where
  initial : S
  transition : S → A → Option (PMF S)
  label : S → Set AP
  no_deadlocks : ∀ s, ∃ a p, transition s a = some p

@[expose] def Enabled {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) (a : A) : Prop :=
  ∃ p, M.transition s a = some p

/-- The weight from `s` to `t` under action `a` is `p t` if the transition at `(s, a)` supplies the
distribution `p`, and zero if the action is disabled. -/
@[expose] def weight {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) (a : A) (t : S) : ℝ≥0∞ :=
  match M.transition s a with
  | none => 0
  | some p => p t

-- Under an enabled transition, the weight is the value of its distribution.
theorem weight_of_transition_eq_some {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} {s : S} {a : A} {p : PMF S} (h : M.transition s a = some p) (t : S) :
    weight M s a t = p t := by
  simp [weight, h]

/-- **Reward structures.** A reward structure for a Markov decision process `M` with states `S`
and actions `A` is a pair `r = (r_state, r_action)` of a state reward function
`r_state : S → ℝ≥0` and an action reward function `r_action : S × A → ℝ≥0`, both with values in
the nonnegative reals. Action rewards are also called transition, impulse or state-action
rewards.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques
for probabilistic systems*, SFM 2011, LNCS 6659, §3, Definition 5.
https://www.prismmodelchecker.org/papers/sfm11.pdf -/
structure RewardStructure {S A AP : Type*} [Fintype S] [Fintype A] (M : MDP S A AP) where
  /-- The state reward function `r_state : S → ℝ≥0`. -/
  state : S → ℝ≥0
  /-- The action reward function `r_action : S × A → ℝ≥0`. -/
  action : S × A → ℝ≥0

/-- The empty list is legal from any state. A list beginning with `(a, t)` is legal from `s` exactly
when `a` is enabled at `s`, the transition to `t` has positive weight, and the remaining list is
legal from `t`. -/
@[expose] def Legal {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) : List (A × S) → Prop
  | [] => True
  | (a, t) :: l => Enabled M s a ∧ 0 < weight M s a t ∧ Legal M t l

/-- Finite paths retain the initial state and every action/successor pair. -/
@[expose] def History {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) :=
  {p : S × List (A × S) // Legal M p.1 p.2}

@[expose] instance instCountableHistory {S A AP : Type*} [Fintype S] [Fintype A] (M : MDP S A AP) :
    Countable (History M) :=
  Subtype.countable

@[expose] def History.origin {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) : S :=
  ρ.val.1

@[expose] def History.last {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) : S :=
  ρ.val.2.foldl (fun _ p => p.2) ρ.origin

@[expose] def History.length {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) : ℕ :=
  ρ.val.2.length

@[expose] def root {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) : History M :=
  ⟨(s, []), True.intro⟩

theorem legal_take {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) (l : List (A × S))
    (h : Legal M s l) (n : ℕ) : Legal M s (l.take n) := by
  induction l generalizing s n with
  | nil => simp [Legal]
  | cons p l ih =>
    cases n with
    | zero => trivial
    | succ n => exact ⟨h.1, h.2.1, ih p.2 h.2.2 n⟩

@[expose] def History.prefix {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) (n : ℕ) : History M :=
  ⟨(ρ.origin, ρ.val.2.take n), legal_take M ρ.origin ρ.val.2 ρ.property n⟩

@[expose] def IsExtension {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ η : History M) (a : A) (t : S) : Prop :=
  η.val = (ρ.origin, ρ.val.2 ++ [(a, t)])

/-- A randomized, history-dependent adversary chooses only enabled actions. -/
structure Adversary {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) where
  actionLaw : History M → PMF A
  admissible : ∀ ρ a, 0 < actionLaw ρ a → Enabled M ρ.last a

@[expose] def Adversary.Deterministic {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (σ : Adversary M) : Prop :=
  ∀ ρ, ∃ a, σ.actionLaw ρ = PMF.pure a

/-- Histories with the same final state receive the same law, regardless of their origins. -/
@[expose] def Adversary.Memoryless {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (σ : Adversary M) : Prop :=
  ∀ ρ η, ρ.last = η.last → σ.actionLaw ρ = σ.actionLaw η

/-- Infinite MDP paths retain actions and have positive, enabled transitions. -/
structure InfinitePath {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) where
  states : ℕ → S
  actions : ℕ → A
  starts : states 0 = s
  step_enabled : ∀ i, Enabled M (states i) (actions i)
  step_pos : ∀ i, 0 < weight M (states i) (actions i) (states (i + 1))

@[expose] def InfinitePath.trace {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} {s : S} (x : InfinitePath M s) (n : ℕ) :
    S × List (A × S) :=
  (x.states 0, List.ofFn (fun i : Fin n => (x.actions i, x.states (i + 1))))

/-- Time zero has no previous action; each later coordinate retains the action just taken. -/
@[expose] def InfinitePath.encode {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} {s : S} (x : InfinitePath M s) : ℕ → Option A × S
  | 0 => (none, x.states 0)
  | n + 1 => (some (x.actions n), x.states (n + 1))

@[expose] def cylinder {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (s : S) (ρ : History M) : Set (InfinitePath M s) :=
  {x | x.trace ρ.length = ρ.val}

instance instMeasurableSpaceInfinitePath {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) : MeasurableSpace (InfinitePath M s) :=
  MeasurableSpace.generateFrom (range (cylinder s : History M → Set (InfinitePath M s)))

@[expose] noncomputable def History.probability {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (σ : Adversary M) (ρ : History M) : ℝ≥0∞ :=
  ∏ i : Fin ρ.length,
    σ.actionLaw (ρ.prefix i) (ρ.val.2.get i).1 *
      weight M (ρ.prefix i).last (ρ.val.2.get i).1 (ρ.val.2.get i).2

-- The probability of a history is the product, over its steps, of the probability of the action
-- taken and the weight of the transition taken.
theorem History.probability_eq_prod {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (σ : Adversary M) (ρ : History M) :
    ρ.probability σ = ∏ i : Fin ρ.length,
      σ.actionLaw (ρ.prefix i) (ρ.val.2.get i).1 *
        weight M (ρ.prefix i).last (ρ.val.2.get i).1 (ρ.val.2.get i).2 := by
  unfold History.probability
  rfl

@[expose] public section

/-- **End component.** For a Markov decision process `M`, a pair `(S', δ')` of a set `S'` of states
and a partial probabilistic transition function `δ'`, represented as `S → A → Option (PMF S)` and
defined only on `S'`, is an end component when:

* it is a sub-MDP of `M`: `S'` is nonempty, every state of `S'` has an action at which `δ'` is
  defined, and wherever `δ'(s', a)` is defined it equals `δ_M(s', a)` and gives positive
  probability only to states of `S'`;
* its underlying graph is strongly connected: for all `s, t ∈ S'` there is a path from `s` to `t`
  along edges `u → v` with `δ'(u, a)(v) > 0` for some action `a`.

The nonemptiness and enabled-action conditions read Definition 6 with Definition 4's assumption
that every state of an MDP has an enabled action, as the source's Example 2 does.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques
for probabilistic systems* (§3, Definition 6, p. 6)][forejt2011automated]. -/
def IsEndComponent {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (S' : Set S) (δ' : S → A → Option (PMF S)) : Prop :=
  S'.Nonempty ∧
    (∀ s a, (δ' s a).isSome → s ∈ S') ∧
    (∀ s ∈ S', ∃ a, (δ' s a).isSome) ∧
    (∀ s a p, δ' s a = some p → M.transition s a = some p ∧ ∀ t, 0 < p t → t ∈ S') ∧
    ∀ s ∈ S', ∀ t ∈ S',
      Relation.ReflTransGen (fun u v => ∃ a p, δ' u a = some p ∧ 0 < p v) s t

/-- **Maximal end component.** An end component `(S', δ')` of `M` is maximal if no distinct end
component `(S'', δ'')` is defined wherever `δ'` is: whenever `δ'(s, a)` is defined, so is
`δ''(s, a)`.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques
for probabilistic systems* (§3, Definition 6, p. 6)][forejt2011automated]. -/
def IsMaximalEndComponent {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (S' : Set S) (δ' : S → A → Option (PMF S)) : Prop :=
  IsEndComponent M S' δ' ∧
    ¬ ∃ (S'' : Set S) (δ'' : S → A → Option (PMF S)),
      IsEndComponent M S'' δ'' ∧ (S'', δ'') ≠ (S', δ') ∧
        ∀ s a, (δ' s a).isSome → (δ'' s a).isSome

end

end Cslib.Probabilistic.MarkovDecisionProcessWanted
