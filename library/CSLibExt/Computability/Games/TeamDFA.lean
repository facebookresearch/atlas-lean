/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Team DFA games

Two players with separate observations try to force a binary DFA to stop in their favour.
`false` indexes member 0 and `true` member 1. A unary automaton schedules the two directed
channels. With `Policy.silent`, each player receives only their private input bit per round.

The definitions follow the ATLAS article *The team DFA game and its communication variant*.

## References

* [M. Coulombe and J. Lynch, *Characterizing the decidability of finite state automata team games
  with communication* (§§1.1–1.2, Definitions 1–2; §3, Definition 3)
  (not read; unverified)][coulombe2022team].
-/

@[expose] public section

namespace Cslib.Games

/-- A team DFA game has finitely many states. The accepting set of its binary automaton is
partitioned into wins for the team and wins for the adversary. Acceptance is checked at the
start of each round, including before the first input.

Source: [M. Coulombe and J. Lynch, *Characterizing the decidability of finite state automata
team games with communication* (§1.1, Definition 1) (not read; unverified)][coulombe2022team]. -/
structure TeamDFAGame (Q : Type*) [Finite Q] where
  /-- The automaton reading all four bits of each round. -/
  machine : DFA Bool Q
  /-- Terminal states won by the two cooperating players. -/
  team : Set Q
  /-- Terminal states won by the universal player. -/
  adversary : Set Q
  /-- No state awards the game to both sides. -/
  disjoint : Disjoint team adversary
  /-- The automaton accepts exactly at terminal states. -/
  terminal : machine.accept = team ∪ adversary

namespace TeamDFAGame

/-- A finite unary clock with two bandwidth schedules. At each stage the value at `i` is
how many bits member `i` sends to the other member, not how many `i` receives.

Source: [M. Coulombe and J. Lynch, *Characterizing the decidability of finite state automata
team games with communication* (§1.2, Definition 2) (not read; unverified)][coulombe2022team]. -/
structure Policy (S : Type*) [Finite S] where
  /-- Clock state in round zero. -/
  start : S
  /-- Clock update after the end exchange. -/
  tick : S → S
  /-- Message lengths after the private inputs and before the moves. -/
  mid : S → Bool → ℕ
  /-- Message lengths after the moves. -/
  final : S → Bool → ℕ

variable {S : Type*} [Finite S] {Q : Type*} [Finite Q]

namespace Policy

/-- The one-state policy with no communication at either stage. -/
def silent : Policy Unit where
  start := ()
  tick := id
  mid _ _ := 0
  final _ _ := 0

variable (P : Policy S)

/-- The policy DFA reads one letter per completed round. It has no acceptance test. -/
def clock : DFA Unit S where
  start := P.start
  step p _ := P.tick p
  accept := ∅

/-- Policy state at the beginning of zero-based round `n`, independent of play. -/
def stateAt (n : ℕ) : S := P.clock.eval (List.replicate n ())

/-- Exact per-sender totals, counting both exchanges, on each aligned block of `r` rounds
following the initial `N` rounds. No bound is imposed on the initial segment.

Source: [M. Coulombe and J. Lynch, *Characterizing the decidability of finite state automata
team games with communication* (§3, Definition 3) (not read; unverified)][coulombe2022team]. -/
def IsRateLimited (r x₀ x₁ N : ℕ) : Prop :=
  ∀ (ℓ : ℕ) (i : Bool), (∑ j ∈ Finset.range r,
    let p := P.stateAt (N + ℓ * r + j)
    P.mid p i + P.final p i) = if i then x₁ else x₀

/-- The bit strings member `i` can send before moving in round `n`. -/
abbrev Mid (n : ℕ) (i : Bool) := Fin (P.mid (P.stateAt n) i) → Bool

/-- The bit strings member `i` can send after moving in round `n`. -/
abbrev Final (n : ℕ) (i : Bool) := Fin (P.final (P.stateAt n) i) → Bool

/-- The adversary observes every input, message and move of a completed round. -/
structure Round (n : ℕ) where
  /-- The two private input bits, indexed by recipient. -/
  input : Bool → Bool
  /-- Simultaneous messages before moving, indexed by sender. -/
  mid : ∀ i, P.Mid n i
  /-- The two bits played by the team. -/
  move : Bool → Bool
  /-- Simultaneous messages after moving, indexed by sender. -/
  final : ∀ i, P.Final n i

/-- All rounds completed before round `n`, in chronological order. -/
abbrev History (n : ℕ) := (j : Fin n) → P.Round j.val

/-- The private inputs and both incoming messages remembered by member `i`. A deterministic
player can recover their own past actions from this history and their strategy. -/
abbrev View (i : Bool) (n : ℕ) :=
  (j : Fin n) → Bool × P.Mid j.val (!i) × P.Final j.val (!i)

/-- On seeing the next private bit, member `i` sends a mid-round message and specifies a
response to the message arriving simultaneously. This response gives the move and then the
end message: there is no new observation between them. Neither can use the incoming end
message, the other move, or any information beyond the player's own observations. -/
abbrev Strategy (i : Bool) :=
  (n : ℕ) → P.View i n → Bool → P.Mid n i × (P.Mid n (!i) → Bool × P.Final n i)

/-- The adversary chooses both bits from the current state and the full transcript so far. -/
abbrev Adversary (Q : Type*) := (n : ℕ) → Q → P.History n → Bool → Bool

/-- Play a round given both private bits. Each mid message is fixed before either is received.
Only the projection of earlier rounds to a player's observations is passed to that player. -/
def round (σ : ∀ i, P.Strategy i) (n : ℕ) (h : P.History n) (b : Bool → Bool) : P.Round n :=
  let plan := fun i ↦ σ i n (fun j ↦ ((h j).input i, (h j).mid (!i), (h j).final (!i))) (b i)
  let reply := fun i ↦ (plan i).2 (plan (!i)).1
  { input := b, mid := fun i ↦ (plan i).1, move := fun i ↦ (reply i).1,
    final := fun i ↦ (reply i).2 }

end Policy

variable (G : TeamDFAGame Q) (P : Policy S)

/-- State and full transcript after `n` rounds. Each round feeds the two adversary bits,
then the two moves, in index order. This total recursion continues past a terminal state;
only the prefix up to the first terminal round boundary counts towards the outcome. -/
def run (σ : ∀ i, P.Strategy i) (τ : P.Adversary Q) : (n : ℕ) → Q × P.History n
  | 0 => (G.machine.start, fun j ↦ Fin.elim0 j)
  | n + 1 =>
    let (q, h) := run σ τ n
    let a := P.round σ n h (τ n q h)
    (G.machine.evalFrom q [a.input false, a.input true, a.move false, a.move true],
      Fin.snoc (α := fun j : Fin (n + 1) ↦ P.Round j.val) h a)

/-- The first terminal state at a round boundary lies in `target`. A run that never stops
satisfies this for neither side. -/
def Wins (target : Set Q) (σ : ∀ i, P.Strategy i) (τ : P.Adversary Q) : Prop :=
  ∃ n, (G.run P σ τ n).1 ∈ G.machine.accept ∩ target ∧
    ∀ k < n, (G.run P σ τ k).1 ∉ G.machine.accept

/-- The team has a pair of local strategies that force a finite win against every fully
informed adversary under communication policy `P`. -/
def HasForcedWinWith : Prop :=
  ∃ σ, ∀ τ, G.Wins P G.team σ τ

/-- The universal player can force its own terminal set against all pairs of local strategies
under policy `P`. Merely preventing a team win is not the objective here. -/
def AdversaryHasForcedWinWith : Prop :=
  ∃ τ, ∀ σ, G.Wins P G.adversary σ τ

/-- The team can force a win without communication. All messages have the unique empty value,
so each member can use only their sequence of private input bits. -/
def HasForcedWin : Prop := G.HasForcedWinWith Policy.silent

end TeamDFAGame

end Cslib.Games
