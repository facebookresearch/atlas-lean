/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Monotone.Defs
public import MathlibExt.GameTheory.StrategicGame
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Senders competing to persuade

Several senders simultaneously choose signals, and the outcome is the information that all the
chosen signals reveal together. An environment records the outcome $\langle P \rangle$ of each set
$P$ of signals and the set $\Pi_i$ of signals each sender $i$ can choose. The feasible outcomes
are the outcomes of the profiles of choices; the environment is Blackwell-connected when, against
any choices of the others, a sender can reach every feasible outcome that is at least as
informative as the others' outcome. When there are finitely many senders, the outcome map is
monotone and each sender can choose a null signal, every sender of a Blackwell-connected
environment can produce, alone, every feasible outcome.

## Main definitions

* `Environment`: the outcome $\langle P \rangle$ of each set $P$ of signals and the set $\Pi_i$ of
  signals of each sender $i$.
* `Environment.IsNullSignal`: a signal whose addition to any set of signals leaves the outcome
  unchanged.
* `Environment.feasibleOutcomes`: the outcomes of the profiles of signals.
* `Environment.IsEquilibrium`, `Environment.IsEquilibriumOutcome`: pure-strategy Nash equilibria
  of the senders' game for given payoffs over outcomes, and their outcomes.
* `Environment.game`: the senders' game as a strategic-form game, when every sender has a
  signal to choose.
* `Environment.IsCollusiveOutcome`, `Environment.HasUniqueCollusiveOutcome`: the outcomes of the
  profiles that maximize the sum of the payoffs, and their uniqueness.
* `Environment.HoldsRegardlessOfPreferences`: a property of payoffs that holds for all payoffs with
  a unique collusive outcome.
* `Environment.HasSameSignals`: every sender has access to the same set of signals.
* `Environment.IsBlackwellConnected`: Blackwell-connectedness.

## Main results

* `Environment.isEquilibrium_iff_isNash`: the equilibria are the pure-strategy Nash equilibria of
  the senders' game.
* `Environment.outcome_union_eq_of_isNullSignal`: adding finitely many null signals to a set of
  signals leaves its outcome unchanged.
* `Environment.IsBlackwellConnected.image_outcome_singleton_eq_feasibleOutcomes`: for finitely
  many senders, a monotone outcome map and a null signal available to each sender, in a
  Blackwell-connected environment the outcomes of the single signals of any one sender are
  exactly the feasible outcomes.

## Implementation notes

In the source, $\langle P \rangle$ is the distribution of posterior beliefs induced from the
common prior by observing the signals in $P$, and outcomes are compared by the Blackwell order.
Here the outcomes form an arbitrary type `T`, and `τ' ≤ τ` reads as `τ` being at least as
informative as `τ'` (in the source's notation, $\tau \succeq \tau'$). The definitions make no
assumption on $\langle \cdot \rangle$. The main result assumes the two properties that the source's
model has (§2.1, p. 304): $\langle \cdot \rangle$ is monotone, and each sender can choose a null
signal. On a partially ordered `T`, `τ' < τ` (that is, `τ' ≤ τ` and `τ' ≠ τ`) reads as `τ` being
strictly more informative than `τ'`.

A profile is a function `π : ι → S` with `π i ∈ Π i` for every sender `i`; its outcome is that of
its set of signals, `Set.range π`. The others' signals in a profile `π` against sender `i` are
`fun j : {j // j ≠ i} => π j`, and sender `i`'s deviation to a signal `s` has the outcome of
`insert s` of their range.

## References

* [M. Gentzkow and E. Kamenica, *Competition in persuasion* (§2.1, pp. 303–304, and §3, Remark 1,
  p. 306)][gentzkow2017competition].
-/

@[expose] public section

namespace Domains.Economics.CompetitionInPersuasion

/-- **Senders competing to persuade.** An environment of senders competing to persuade consists
of a set $\iota$ of senders, a set $S$ of signals and a set $T$ of outcomes, together with the
outcome $\langle P \rangle \in T$ of each set $P \subseteq S$ of signals and, for each sender
$i \in \iota$, the set $\Pi_i \subseteq S$ of signals that sender $i$ can choose. The outcome map
$P \mapsto \langle P \rangle$ and the sets $\Pi_i$ are arbitrary.

Source: introduced here, for the model of [M. Gentzkow and E. Kamenica, *Competition in
persuasion* (§2.1, pp. 303–304)][gentzkow2017competition], in which the senders share a prior
over the states, signals are random variables with state-dependent laws, $\langle P \rangle$ is
the distribution of posterior beliefs induced from the prior by observing the signals in $P$,
there are finitely many senders, and each $\Pi_i$ contains the null signal. -/
structure Environment (ι S T : Type*) where
  /-- The outcome $\langle P \rangle$ of a set $P$ of signals. -/
  outcome : Set S → T
  /-- The set $\Pi_i$ of signals that sender $i$ can choose. -/
  signals : ι → Set S

namespace Environment

variable {ι S T : Type*} (E : Environment ι S T)

/-- **Null signal of senders competing to persuade.** In an environment of senders competing to
persuade with a set $S$ of signals, in which each set $P \subseteq S$ of signals has an outcome
$\langle P \rangle$, a signal $\underline\pi \in S$ is null when adding it to any set of signals
leaves the outcome unchanged: $\langle P \cup \{\underline\pi\} \rangle = \langle P \rangle$ for
every $P \subseteq S$.

Source: introduced here, for the null signal of [M. Gentzkow and E. Kamenica, *Competition in
persuasion* (§2.1, p. 304)][gentzkow2017competition], where $\langle P \rangle$ is the
distribution of posterior beliefs induced from a common prior by observing the signals in $P$. -/
def IsNullSignal (s : S) : Prop :=
  ∀ P : Set S, E.outcome (insert s P) = E.outcome P

/-- **Feasible outcomes of senders competing to persuade.** In an environment of senders competing
to persuade with a set $\iota$ of senders and a set $S$ of signals, in which each set
$P \subseteq S$ of signals has an outcome $\langle P \rangle$ in a set $T$ of outcomes and each
sender $i$ can choose the signals in $\Pi_i \subseteq S$, the feasible outcomes are the outcomes
$\langle \pi \rangle = \langle \{\pi_i : i \in \iota\} \rangle$ of the profiles
$\pi \in \Pi = \prod_{i \in \iota} \Pi_i$.

Source: introduced here, for the feasible outcomes of [M. Gentzkow and E. Kamenica, *Competition
in persuasion* (§2.1, p. 303)][gentzkow2017competition], where $\langle P \rangle$ is the
distribution of posterior beliefs induced from a common prior by observing the signals in $P$. -/
def feasibleOutcomes : Set T :=
  (fun π : ι → S => E.outcome (Set.range π)) '' Set.univ.pi E.signals

/-- **Equilibrium of senders competing to persuade.** In an environment of senders competing to
persuade with a set $\iota$ of senders and a set $S$ of signals, in which each set $P \subseteq S$
of signals has an outcome $\langle P \rangle$ in a set $T$ of outcomes and each sender $i$ can
choose the signals in $\Pi_i \subseteq S$, let each sender $i$ have the payoff
$v_i(\tau) \in \mathbb{R}$ at each outcome $\tau \in T$. A profile
$\pi \in \Pi = \prod_{i \in \iota} \Pi_i$ is an equilibrium, a pure-strategy Nash equilibrium of the
game in which each sender $i$ chooses a signal in $\Pi_i$ and gets $v_i(\langle \pi \rangle)$, when
no sender gains by changing its own signal:
$v_i(\langle \pi_{-i} \cup \pi_i' \rangle) \le v_i(\langle \pi \rangle)$ for every sender $i$ and
every $\pi_i' \in \Pi_i$. Here $\langle \pi \rangle = \langle \{\pi_j : j \in \iota\} \rangle$ and
$\langle \pi_{-i} \cup \pi_i' \rangle = \langle \{\pi_j : j \ne i\} \cup \{\pi_i'\} \rangle$.

Source: introduced here, for the equilibria of [M. Gentzkow and E. Kamenica, *Competition in
persuasion* (§2.1, p. 303)][gentzkow2017competition], where $\langle P \rangle$ is the
distribution of posterior beliefs induced from a common prior by observing the signals in $P$. -/
def IsEquilibrium (v : ι → T → ℝ) (π : ι → S) : Prop :=
  π ∈ Set.univ.pi E.signals ∧
    ∀ i, ∀ s ∈ E.signals i,
      v i (E.outcome (insert s (Set.range fun j : {j // j ≠ i} => π j))) ≤
        v i (E.outcome (Set.range π))

/-- **Equilibrium outcome of senders competing to persuade.** In an environment of senders competing
to persuade with a set $\iota$ of senders and a set $S$ of signals, in which each set
$P \subseteq S$ of signals has an outcome $\langle P \rangle$ in a set $T$ of outcomes and each
sender $i$ can choose the signals in $\Pi_i \subseteq S$, let each sender $i$ have the payoff
$v_i(\tau) \in \mathbb{R}$ at each outcome $\tau \in T$. An outcome $\tau$ is an equilibrium outcome
when $\tau = \langle \pi \rangle = \langle \{\pi_i : i \in \iota\} \rangle$ for a profile
$\pi \in \prod_{i \in \iota} \Pi_i$ that is a pure-strategy Nash equilibrium: no sender $i$ gains by
changing its own signal,
$v_i(\langle \{\pi_j : j \ne i\} \cup \{\pi_i'\} \rangle) \le v_i(\langle \pi \rangle)$ for every
$\pi_i' \in \Pi_i$.

Source: introduced here, for the equilibrium outcomes of [M. Gentzkow and E. Kamenica,
*Competition in persuasion* (§2.1, p. 303)][gentzkow2017competition], where $\langle P \rangle$ is
the distribution of posterior beliefs induced from a common prior by observing the signals in
$P$. -/
def IsEquilibriumOutcome (v : ι → T → ℝ) (τ : T) : Prop :=
  ∃ π, E.IsEquilibrium v π ∧ E.outcome (Set.range π) = τ

/-- **Game of senders competing to persuade.** In an environment of senders competing to persuade
with a set $\iota$ of senders and a set $S$ of signals, in which each set $P \subseteq S$ of signals
has an outcome $\langle P \rangle$ in a set $T$ of outcomes and each sender $i$ can choose the
signals in a nonempty set $\Pi_i \subseteq S$, let each sender $i$ have the payoff
$v_i(\tau) \in \mathbb{R}$ at each outcome $\tau \in T$. The senders' game is the strategic-form
game in which each sender $i$ chooses a signal in $\Pi_i$ and gets $v_i(\langle \pi \rangle)$ at
each profile $\pi$ of the chosen signals, where
$\langle \pi \rangle = \langle \{\pi_j : j \in \iota\} \rangle$.

Source: introduced here, for the game of [M. Gentzkow and E. Kamenica, *Competition in
persuasion* (§2.1, p. 303)][gentzkow2017competition], where $\langle P \rangle$ is the
distribution of posterior beliefs induced from a common prior by observing the signals in $P$. -/
def game (v : ι → T → ℝ) (hne : ∀ i, (E.signals i).Nonempty) :
    MathlibExt.GameTheory.StrategicGame ι fun i => E.signals i where
  payoff i π := v i (E.outcome (Set.range fun j => (π j : S)))
  strategy_nonempty i := (hne i).to_subtype

/-- **Equilibria of senders competing to persuade are the Nash equilibria of their game.** In an
environment of senders competing to persuade with a set $\iota$ of senders and a set $S$ of signals,
in which each set $P \subseteq S$ of signals has an outcome $\langle P \rangle$ in a set $T$ of
outcomes and each sender $i$ can choose the signals in a nonempty set $\Pi_i \subseteq S$, let each
sender $i$ have the payoff $v_i(\tau) \in \mathbb{R}$ at each outcome $\tau \in T$. A profile
$\pi \in \prod_{i \in \iota} \Pi_i$ is an equilibrium, that is,
$v_i(\langle \{\pi_j : j \ne i\} \cup \{\pi_i'\} \rangle) \le v_i(\langle \pi \rangle)$ for every
sender $i$ and every $\pi_i' \in \Pi_i$, with
$\langle \pi \rangle = \langle \{\pi_j : j \in \iota\} \rangle$, if and only if it is a
pure-strategy Nash equilibrium of the strategic-form game in which each sender $i$ chooses a signal
in $\Pi_i$ and gets $v_i(\langle \pi \rangle)$.

Source: derived here. -/
theorem isEquilibrium_iff_isNash [DecidableEq ι] (v : ι → T → ℝ)
    (hne : ∀ i, (E.signals i).Nonempty) (π : ∀ i, E.signals i) :
    E.IsEquilibrium v (fun i => (π i : S)) ↔ (E.game v hne).IsNash π := by
  have hrange : ∀ i (t : E.signals i),
      Set.range (fun j => ((Function.update π i t j : E.signals j) : S)) =
        insert (t : S) (Set.range fun j : {j // j ≠ i} => (π j : S)) := by
    intro i t
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, rfl⟩
      rcases eq_or_ne j i with rfl | hj
      · exact Or.inl (by rw [Function.update_self])
      · exact Or.inr ⟨⟨j, hj⟩, by rw [Function.update_of_ne hj]⟩
    · rintro (rfl | ⟨⟨j, hj⟩, rfl⟩)
      · exact ⟨i, by rw [Function.update_self]⟩
      · exact ⟨j, by rw [Function.update_of_ne hj]⟩
  rw [MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le]
  constructor
  · rintro ⟨-, h⟩ i t
    change v i (E.outcome (Set.range fun j => ((Function.update π i t j : E.signals j) : S))) ≤
      v i (E.outcome (Set.range fun j => (π j : S)))
    rw [hrange]
    exact h i t t.2
  · intro h
    refine ⟨fun i _ => (π i).2, fun i s hs => ?_⟩
    have hle := h i ⟨s, hs⟩
    change v i (E.outcome (Set.range fun j =>
      ((Function.update π i ⟨s, hs⟩ j : E.signals j) : S))) ≤
        v i (E.outcome (Set.range fun j => (π j : S))) at hle
    rwa [hrange] at hle

/-- **Collusive outcome of senders competing to persuade.** In an environment of senders competing
to persuade with a finite set $\iota$ of senders and a set $S$ of signals, in which each set
$P \subseteq S$ of signals has an outcome $\langle P \rangle$ in a set $T$ of outcomes and each
sender $i$ can choose the signals in $\Pi_i \subseteq S$, let each sender $i$ have the payoff
$v_i(\tau) \in \mathbb{R}$ at each outcome $\tau \in T$. An outcome $\tau$ is a collusive outcome
when $\tau = \langle \pi \rangle = \langle \{\pi_i : i \in \iota\} \rangle$ for a profile
$\pi \in \Pi = \prod_{i \in \iota} \Pi_i$ that maximizes the sum of the payoffs over $\Pi$:
$\sum_{i \in \iota} v_i(\langle \pi' \rangle) \le \sum_{i \in \iota} v_i(\langle \pi \rangle)$ for
every $\pi' \in \Pi$.

Source: introduced here, for the collusive outcomes of [M. Gentzkow and E. Kamenica, *Competition
in persuasion* (§2.1, p. 303)][gentzkow2017competition], where $\langle P \rangle$ is the
distribution of posterior beliefs induced from a common prior by observing the signals in $P$. -/
def IsCollusiveOutcome [Fintype ι] (v : ι → T → ℝ) (τ : T) : Prop :=
  ∃ π ∈ Set.univ.pi E.signals,
    (∀ π' ∈ Set.univ.pi E.signals,
      ∑ i, v i (E.outcome (Set.range π')) ≤ ∑ i, v i (E.outcome (Set.range π))) ∧
    E.outcome (Set.range π) = τ

/-- **Unique collusive outcome of senders competing to persuade.** In an environment of senders
competing to persuade with a finite set $\iota$ of senders and a set $S$ of signals, in which each
set $P \subseteq S$ of signals has an outcome $\langle P \rangle$ in a set $T$ of outcomes and each
sender $i$ can choose the signals in $\Pi_i \subseteq S$, let each sender $i$ have the payoff
$v_i(\tau) \in \mathbb{R}$ at each outcome $\tau \in T$. The collusive outcome is unique when
exactly one $\tau \in T$ is a collusive outcome:
$\tau = \langle \pi \rangle = \langle \{\pi_i : i \in \iota\} \rangle$ for a profile
$\pi \in \Pi = \prod_{i \in \iota} \Pi_i$ that maximizes
$\sum_{i \in \iota} v_i(\langle \pi \rangle)$ over $\Pi$.

Source: introduced here, for the uniqueness of the collusive outcome assumed in [M. Gentzkow and
E. Kamenica, *Competition in persuasion* (§2.1, p. 304)][gentzkow2017competition], where
$\langle P \rangle$ is the distribution of posterior beliefs induced from a common prior by
observing the signals in $P$. -/
def HasUniqueCollusiveOutcome [Fintype ι] (v : ι → T → ℝ) : Prop :=
  ∃! τ, E.IsCollusiveOutcome v τ

/-- **Results of senders competing to persuade that hold regardless of preferences.** In an
environment of senders competing to persuade with a finite set $\iota$ of senders and a set $S$ of
signals, in which each set $P \subseteq S$ of signals has an outcome $\langle P \rangle$ in a set
$T$ of outcomes and each sender $i$ can choose the signals in $\Pi_i \subseteq S$, a property $R$ of
payoffs $v = (v_i)_{i \in \iota}$, $v_i \colon T \to \mathbb{R}$, holds regardless of preferences
when $R(v)$ holds for all payoffs $v$ for which the collusive outcome is unique: exactly one outcome
is $\langle \pi \rangle = \langle \{\pi_i : i \in \iota\} \rangle$ for a profile
$\pi \in \Pi = \prod_{i \in \iota} \Pi_i$ that maximizes
$\sum_{i \in \iota} v_i(\langle \pi \rangle)$ over $\Pi$.

Source: introduced here, for the results that hold regardless of preferences in [M. Gentzkow and
E. Kamenica, *Competition in persuasion* (§2.1, p. 304)][gentzkow2017competition], where
$\langle P \rangle$ is the distribution of posterior beliefs induced from a common prior by
observing the signals in $P$. -/
def HoldsRegardlessOfPreferences [Fintype ι] (R : (ι → T → ℝ) → Prop) : Prop :=
  ∀ v, E.HasUniqueCollusiveOutcome v → R v

/-- **Senders competing to persuade with access to the same signals.** In an environment of
senders competing to persuade with a set $\iota$ of senders, in which each sender $i$ can choose
the signals in a set $\Pi_i$, every sender has access to the same signals when $\Pi_i = \Pi_j$
for all senders $i, j \in \iota$.

Source: [M. Gentzkow and E. Kamenica, *Competition in persuasion* (§2.1,
p. 303)][gentzkow2017competition]. -/
def HasSameSignals : Prop :=
  ∀ i j, E.signals i = E.signals j

/-- **Blackwell-connected environment of senders competing to persuade.** In an environment of
senders competing to persuade with a set $\iota$ of senders and a set $S$ of signals, in which each
set $P \subseteq S$ of signals has an outcome $\langle P \rangle$ in a set $T$ of outcomes and each
sender $i$ can choose the signals in $\Pi_i \subseteq S$, let the outcomes carry a relation $\le$,
with $\tau' \le \tau$ read as $\tau$ being at least as informative as $\tau'$. The environment is
Blackwell-connected when for every sender $i$, every profile
$\pi \in \Pi = \prod_{j \in \iota} \Pi_j$ and every profile $\pi_{-i}' \in \prod_{j \ne i} \Pi_j$ of
the other senders with $\langle \pi_{-i}' \rangle \le \langle \pi \rangle$, some $\pi_i \in \Pi_i$
has $\langle \pi_{-i}' \cup \pi_i \rangle = \langle \pi \rangle$. Here
$\langle \pi \rangle = \langle \{\pi_j : j \in \iota\} \rangle$,
$\langle \pi_{-i}' \rangle = \langle \{\pi_j' : j \ne i\} \rangle$ and
$\langle \pi_{-i}' \cup \pi_i \rangle = \langle \{\pi_j' : j \ne i\} \cup \{\pi_i\} \rangle$.

Source: introduced here, for the Blackwell-connected information environments of [M. Gentzkow
and E. Kamenica, *Competition in persuasion* (§3, p. 305)][gentzkow2017competition], where
$\langle P \rangle$ is the distribution of posterior beliefs induced from a common prior by
observing the signals in $P$ and $\le$ is the Blackwell order, in which $\tau$ is above $\tau'$
when $\tau$ is a mean-preserving spread of $\tau'$ (§2.1, p. 303). -/
def IsBlackwellConnected [LE T] : Prop :=
  ∀ i, ∀ π ∈ Set.univ.pi E.signals, ∀ σ ∈ Set.univ.pi (fun j : {j // j ≠ i} => E.signals j),
    E.outcome (Set.range σ) ≤ E.outcome (Set.range π) →
      ∃ s ∈ E.signals i, E.outcome (insert s (Set.range σ)) = E.outcome (Set.range π)

/-- **Adding null signals of senders competing to persuade.** In an environment of senders
competing to persuade with a set $S$ of signals, in which each set $P \subseteq S$ of signals has
an outcome $\langle P \rangle$, let $N \subseteq S$ be a finite set of null signals: each
$\underline\pi \in N$ has $\langle Q \cup \{\underline\pi\} \rangle = \langle Q \rangle$ for every
$Q \subseteq S$. Then $\langle P \cup N \rangle = \langle P \rangle$ for every $P \subseteq S$.

Source: derived here, for the null signal of [M. Gentzkow and E. Kamenica, *Competition in
persuasion* (§2.1, p. 304)][gentzkow2017competition]. -/
theorem outcome_union_eq_of_isNullSignal {N : Set S} (hN : N.Finite)
    (hnull : ∀ s ∈ N, E.IsNullSignal s) (P : Set S) : E.outcome (P ∪ N) = E.outcome P := by
  induction N, hN using Set.Finite.induction_on with
  | empty => rw [Set.union_empty]
  | @insert a N _ _ ih =>
    rw [Set.union_insert, hnull a (Set.mem_insert a N),
      ih fun s hs => hnull s (Set.mem_insert_of_mem a hs)]

/-- **In a Blackwell-connected environment every sender alone produces every feasible outcome.**
In an environment of senders competing to persuade with a finite set $\iota$ of senders and a set
$S$ of signals, let each set $P \subseteq S$ of signals have an outcome $\langle P \rangle$ in a
set $T$ preordered by $\le$, with $\tau' \le \tau$ read as $\tau$ being at least as informative as
$\tau'$, and let each sender $i$ choose from a set $\Pi_i \subseteq S$ of signals. Suppose that:

1. the outcome is monotone: $P' \subseteq P$ implies $\langle P' \rangle \le \langle P \rangle$;
2. each $\Pi_i$ contains a null signal $\underline\pi_i$:
   $\langle P \cup \{\underline\pi_i\} \rangle = \langle P \rangle$ for every $P \subseteq S$;
3. the environment is Blackwell-connected: for every sender $i$, every profile
   $\pi \in \Pi = \prod_{j \in \iota} \Pi_j$ and every profile
   $\pi_{-i}' \in \prod_{j \ne i} \Pi_j$ of the other senders with
   $\langle \pi_{-i}' \rangle \le \langle \pi \rangle$, some $\pi_i \in \Pi_i$ has
   $\langle \pi_{-i}' \cup \pi_i \rangle = \langle \pi \rangle$, where
   $\langle \pi \rangle = \langle \{\pi_j : j \in \iota\} \rangle$,
   $\langle \pi_{-i}' \rangle = \langle \{\pi_j' : j \ne i\} \rangle$ and
   $\langle \pi_{-i}' \cup \pi_i \rangle = \langle \{\pi_j' : j \ne i\} \cup \{\pi_i\} \rangle$.

Then every sender can produce every feasible outcome alone: for every sender $i$,
$\{\langle \{\pi_i\} \rangle : \pi_i \in \Pi_i\} = \{\langle \pi \rangle : \pi \in \Pi\}$.

Source: [M. Gentzkow and E. Kamenica, *Competition in persuasion* (§3, Remark 1,
p. 306)][gentzkow2017competition], which is stated there for $n$ senders whose sets $\Pi_i$
contain the null signal, with $\langle P \rangle$ the distribution of posterior beliefs induced
from a common prior by observing the signals in $P$, ordered by the Blackwell order, under which
$\langle P \rangle$ is above $\langle P' \rangle$ whenever $P' \subseteq P$ (§2.1,
pp. 303–304). -/
theorem IsBlackwellConnected.image_outcome_singleton_eq_feasibleOutcomes [Preorder T] [Finite ι]
    {E : Environment ι S T} (hmono : Monotone E.outcome)
    (hnull : ∀ i, ∃ s ∈ E.signals i, E.IsNullSignal s) (hBC : E.IsBlackwellConnected) (i : ι) :
    (fun s => E.outcome {s}) '' E.signals i = E.feasibleOutcomes := by
  classical
  choose n hnmem hn using hnull
  -- The other senders play null signals.
  let σ : {j // j ≠ i} → S := fun j => n j
  have hσ : ∀ P, E.outcome (P ∪ Set.range σ) = E.outcome P :=
    E.outcome_union_eq_of_isNullSignal (Set.finite_range σ) (by rintro _ ⟨j, rfl⟩; exact hn j)
  have hsingle : ∀ s, E.outcome (insert s (Set.range σ)) = E.outcome {s} := fun s => by
    rw [← Set.singleton_union, hσ]
  ext τ
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨Function.update n i s, fun j _ => ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa using hs
      · simpa [Function.update_of_ne hj] using hnmem j
    · have hrange : Set.range (Function.update n i s) = insert s (Set.range σ) := by
        ext x
        simp only [Set.mem_range, Set.mem_insert_iff, σ]
        constructor
        · rintro ⟨j, rfl⟩
          rcases eq_or_ne j i with rfl | hj
          · simp
          · exact Or.inr ⟨⟨j, hj⟩, (Function.update_of_ne hj s n).symm⟩
        · rintro (rfl | ⟨⟨j, hj⟩, rfl⟩)
          · exact ⟨i, by simp⟩
          · exact ⟨j, Function.update_of_ne hj s n⟩
      simp only [hrange, hsingle]
  · rintro ⟨π, hπ, rfl⟩
    have hle : E.outcome (Set.range σ) ≤ E.outcome (Set.range π) := by
      rw [← Set.empty_union (Set.range σ), hσ]
      exact hmono (Set.empty_subset _)
    obtain ⟨s, hs, hsπ⟩ := hBC i π hπ σ (fun j _ => hnmem j) hle
    exact ⟨s, hs, show E.outcome {s} = E.outcome (Set.range π) by rw [← hsingle, hsπ]⟩

end Environment

end Domains.Economics.CompetitionInPersuasion
