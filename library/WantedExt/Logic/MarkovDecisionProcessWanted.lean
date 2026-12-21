/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Markov decision processes and adversaries
-/

@[expose] public section

open MeasureTheory Set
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

def Enabled {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) (a : A) : Prop :=
  ∃ p, M.transition s a = some p

/-- The weight from `s` to `t` under action `a` is `p t` if the transition at `(s, a)` supplies the
distribution `p`, and zero if the action is disabled. -/
def weight {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) (a : A) (t : S) : ℝ≥0∞ :=
  match M.transition s a with
  | none => 0
  | some p => p t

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
def Legal {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) : List (A × S) → Prop
  | [] => True
  | (a, t) :: l => Enabled M s a ∧ 0 < weight M s a t ∧ Legal M t l

/-- Finite paths retain the initial state and every action/successor pair. -/
def History {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) :=
  {p : S × List (A × S) // Legal M p.1 p.2}

instance {S A AP : Type*} [Fintype S] [Fintype A] (M : MDP S A AP) :
    Countable (History M) :=
  Subtype.countable

def History.origin {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) : S :=
  ρ.val.1

def History.last {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) : S :=
  ρ.val.2.foldl (fun _ p => p.2) ρ.origin

def History.length {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) : ℕ :=
  ρ.val.2.length

def root {S A AP : Type*} [Fintype S] [Fintype A]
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

def History.prefix {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) (n : ℕ) : History M :=
  ⟨(ρ.origin, ρ.val.2.take n), legal_take M ρ.origin ρ.val.2 ρ.property n⟩

def IsExtension {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ η : History M) (a : A) (t : S) : Prop :=
  η.val = (ρ.origin, ρ.val.2 ++ [(a, t)])

/-- A randomized, history-dependent adversary chooses only enabled actions. -/
structure Adversary {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) where
  actionLaw : History M → PMF A
  admissible : ∀ ρ a, 0 < actionLaw ρ a → Enabled M ρ.last a

def Adversary.Deterministic {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (σ : Adversary M) : Prop :=
  ∀ ρ, ∃ a, σ.actionLaw ρ = PMF.pure a

/-- Histories with the same final state receive the same law, regardless of their origins. -/
def Adversary.Memoryless {S A AP : Type*} [Fintype S] [Fintype A]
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

def InfinitePath.trace {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} {s : S} (x : InfinitePath M s) (n : ℕ) :
    S × List (A × S) :=
  (x.states 0, List.ofFn (fun i : Fin n => (x.actions i, x.states (i + 1))))

/-- Time zero has no previous action; each later coordinate retains the action just taken. -/
def InfinitePath.encode {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} {s : S} (x : InfinitePath M s) : ℕ → Option A × S
  | 0 => (none, x.states 0)
  | n + 1 => (some (x.actions n), x.states (n + 1))

def cylinder {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (s : S) (ρ : History M) : Set (InfinitePath M s) :=
  {x | x.trace ρ.length = ρ.val}

instance {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) : MeasurableSpace (InfinitePath M s) :=
  MeasurableSpace.generateFrom (range (cylinder s : History M → Set (InfinitePath M s)))

noncomputable def History.probability {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (σ : Adversary M) (ρ : History M) : ℝ≥0∞ :=
  ∏ i : Fin ρ.length,
    σ.actionLaw (ρ.prefix i) (ρ.val.2.get i).1 *
      weight M (ρ.prefix i).last (ρ.val.2.get i).1 (ρ.val.2.get i).2

/--
A labelled finite MDP and an admissible randomized adversary induce a labelled DTMC on the
countable type of action-sensitive finite histories. Exactly the one-step extensions can
receive mass, with weight equal to the adversary's action probability times the transition
probability. For every chosen start, decoding the induced chain gives a probability measure
on the cylinder σ-algebra of infinite MDP paths, with the corresponding product formula.
Deterministic adversaries are enabled-action selectors; memoryless adversaries are state-based
action laws and have a finite labelled quotient on `Option A × S`, retaining both the previous
action and the current state. Its path law agrees with the encoded action-and-state path law
from every chosen start, with `none` marking time zero. The finite state and optional-action
types have discrete σ-algebras; encoded sequences have the product σ-algebra.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques
for probabilistic systems*, SFM 2011, LNCS 6659, §3, Definitions 4, 7, 8 and 10, and the
quotient-chain discussion following Definition 11.
https://www.prismmodelchecker.org/papers/sfm11.pdf
-/
public theorem_wanted adversary_induced_chain_exists
    (S A AP : Type*) [Fintype S] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace (Option A)] [DiscreteMeasurableSpace (Option A)]
    (M : MDP S A AP) (σ : Adversary M) :
    (σ.Deterministic ↔
      ∃ d : History M → A,
        (∀ ρ, Enabled M ρ.last (d ρ)) ∧
        ∀ ρ, σ.actionLaw ρ = PMF.pure (d ρ)) ∧
    (σ.Memoryless ↔
      ∃ policy : S → PMF A,
        (∀ s a, 0 < policy s a → Enabled M s a) ∧
        ∀ ρ, σ.actionLaw ρ = policy ρ.last) ∧
    ∃ D : DTMC (History M) AP,
      D.initial = root M M.initial ∧
      (∀ ρ, D.label ρ = M.label ρ.last) ∧
      (∀ (ρ η : History M) (a : A) (t : S), IsExtension ρ η a t →
        D.transition ρ η = σ.actionLaw ρ a * weight M ρ.last a t) ∧
      (∀ ρ η, (¬ ∃ a t, IsExtension ρ η a t) → D.transition ρ η = 0) ∧
      ∃ (decode : ∀ s, D.InfinitePath (root M s) → InfinitePath M s)
        (μ : ∀ s, Measure (InfinitePath M s)),
        (∀ s,
          Measurable (decode s) ∧
          (∀ x n, (x.states n).val = (decode s x).trace n) ∧
          μ s = Measure.map (decode s) (D.pathMeasure (root M s)) ∧
          IsProbabilityMeasure (μ s) ∧
          ∀ ρ : History M, ρ.origin = s → μ s (cylinder s ρ) = ρ.probability σ) ∧
        (σ.Memoryless →
          ∃ F : DTMC (Option A × S) AP,
            F.initial = (none, M.initial) ∧
            (∀ q, F.label q = M.label q.2) ∧
            (∀ (o : Option A) (s : S) (a : A) (t : S),
              F.transition (o, s) (some a, t) =
                σ.actionLaw (root M s) a * weight M s a t) ∧
            (∀ (o : Option A) (s t : S), F.transition (o, s) (none, t) = 0) ∧
            ∀ s,
              Measurable (fun x : InfinitePath M s => x.encode) ∧
              Measurable (fun x : F.InfinitePath (none, s) => x.states) ∧
              Measure.map (fun x : InfinitePath M s => x.encode) (μ s) =
                Measure.map (fun x : F.InfinitePath (none, s) => x.states)
                  (F.pathMeasure (none, s)))

end Cslib.Probabilistic.MarkovDecisionProcessWanted
