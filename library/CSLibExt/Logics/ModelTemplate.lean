/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.FinRange

/-!
# Model templates for computational strategies

A model template is a nonempty countable family of finite concurrent games with imperfect
information over one finite nonempty player set, with actions and atomic propositions drawn
from common sets. Computational strategies are Turing machines that read histories of
observations, and general computational strategies also read the game, so the source and the
ATLAS roadmap page *Model templates for computational strategies* fix a representation of games
and observations by words over the alphabet `{0, 1, #}`.

## Main definitions

* `Game`: a finite concurrent game with imperfect information, with states `0, …, n - 1`.
* `ModelTemplate`: a nonempty countable family of games, repetitions allowed.
* `Symbol`, `binary`, `encodeList`: the alphabet `{0, 1, #}`, binary numerals and lists.
* `Game.encode`, `Game.encodeObservation`: the representation of a game and of an
  observation.

## References

* [C. Dima and W. Jamroga, *Computationally Feasible Strategies*][dima2023computationally]
-/

public section

namespace Cslib.Logic.ComputationalStrategies

/-- **Finite concurrent game with imperfect information.** For a finite nonempty set `I` of
players and common sets `Act` of actions and `PV` of atomic propositions, a game has finitely
many states `0, …, n - 1` with `n ≥ 1`, an initial state, a finite set of propositions from `PV`
with a valuation giving each proposition the set of states where it holds, and a finite nonempty
set of actions from `Act`. Each player `a` has an equivalence relation `∼_a` on the states, whose
classes `[q]_a` are the observations of `a`, and a nonempty set `R_a(q)` of available actions of
the game at each state `q`, the same at states that `a` cannot distinguish. At `q` all players
move at once: each profile `b` with `b a ∈ R_a(q)` for every player `a` has exactly one successor
`t(q, b)`.

The states are numbered, which fixes the order on states that the representation `Game.encode`
uses. Each game uses the finitely many propositions of `props`, and the others hold nowhere; this
finiteness, which the finite representation of a game needs, is a choice of this module.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§2, Definition 2.1 and the observations; §3.1, Definition 3.1)][dima2023computationally]. -/
structure Game (I Act PV : Type*) where
  /-- The player set is finite. -/
  finitePlayers : Finite I
  /-- There is at least one player. -/
  nonemptyPlayers : Nonempty I
  /-- The number of states; the states are `0, …, numStates - 1`. -/
  numStates : ℕ
  /-- There is at least one state. -/
  numStates_pos : 0 < numStates
  /-- The initial state `q₀`. -/
  initial : Fin numStates
  /-- The finitely many atomic propositions the game uses, drawn from the common set `PV`. -/
  props : Finset PV
  /-- The valuation: the set of states where each atomic proposition holds. -/
  val : PV → Finset (Fin numStates)
  /-- A proposition the game does not use holds at no state. -/
  val_eq_empty : ∀ p, p ∉ props → val p = ∅
  /-- The game's finite set of actions, drawn from the common set `Act`. -/
  actions : Finset Act
  /-- The game has at least one action. -/
  actions_nonempty : actions.Nonempty
  /-- The indistinguishability relation `∼_a` of each player `a`. -/
  indist : I → Setoid (Fin numStates)
  /-- Indistinguishability is decidable; this only lets the representation list it. -/
  decIndist : ∀ a, DecidableRel (indist a).r
  /-- The set `R_a(q)` of actions available to player `a` at state `q`. -/
  rep : I → Fin numStates → Finset Act
  /-- Available actions are actions of the game. -/
  rep_subset : ∀ a q, rep a q ⊆ actions
  /-- Every player has an available action at every state. -/
  rep_nonempty : ∀ a q, (rep a q).Nonempty
  /-- Indistinguishable states offer a player the same available actions. -/
  rep_eq_of_indist : ∀ a q q', (indist a).r q q' → rep a q = rep a q'
  /-- The successor `t(q, b)` of a state `q` under an available action profile `b`. -/
  trans : (q : Fin numStates) → (b : I → Act) → (∀ a, b a ∈ rep a q) → Fin numStates

/-- **Model template.** A nonempty countable family `(M_k)` of finite concurrent games with
imperfect information, all with one finite nonempty set `I` of players and with their actions
and atomic propositions taken from common sets `Act` and `PV`. Repetitions are allowed, and the
family may consist of a single game.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§3.1, Definition 3.1; §5.3, opening, for a single game)][dima2023computationally]. -/
structure ModelTemplate (I Act PV : Type*) where
  /-- The index set of the family. -/
  Index : Type
  /-- The family is countable. -/
  countableIndex : Countable Index
  /-- The family is nonempty. -/
  nonemptyIndex : Nonempty Index
  /-- The games of the family. -/
  game : Index → Game I Act PV

/-- **Symbols of the representation.** The alphabet `{0, 1, #}` of the representation of
games and observations, the input alphabet of computational strategies.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§3.2, Remark 1)][dima2023computationally]. -/
inductive Symbol where
  /-- The digit `0`. -/
  | zero
  /-- The digit `1`. -/
  | one
  /-- The separator `#`. -/
  | sep
  deriving Repr

/-- Equality of symbols is decidable. -/
instance instDecidableEqSymbol : DecidableEq Symbol
  | .zero, .zero | .one, .one | .sep, .sep => isTrue rfl
  | .zero, .one | .zero, .sep | .one, .zero | .one, .sep | .sep, .zero | .sep, .one =>
    isFalse Symbol.noConfusion

/-- **Binary numeral.** The binary numeral of `n` over the digits `0` and `1`, most significant
digit first and without leading zeros; the numeral of `0` is the single digit `0`.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§3.2, Remark 1)][dima2023computationally]; the numbering from zero without leading zeros is a
convention of the ATLAS roadmap page *Model templates for computational strategies*. -/
def binary (n : ℕ) : List Symbol :=
  (Nat.toDigits 2 n).map fun c => if c = '0' then .zero else .one

/-- `binary n` is the binary numeral `Nat.toDigits 2 n` of core, written over `{0, 1}`. -/
theorem binary_def (n : ℕ) :
    binary n = (Nat.toDigits 2 n).map fun c => if c = '0' then .zero else .one := by
  rw [binary]

/-- **Represented list.** A list, tuple or enumeration of a set with entries `w₁, …, w_k` is
the word `#00# w₁ # w₂ # ⋯ # w_k #01#`: the delimiters `#00#` and `#01#` open and close it, and
`#` separates consecutive entries.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§3.2, Remark 1)][dima2023computationally]. -/
def encodeList (ws : List (List Symbol)) : List Symbol :=
  [Symbol.sep, .zero, .zero, .sep] ++ [Symbol.sep].intercalate ws ++ [.sep, .zero, .one, .sep]

/-- `encodeList ws` is `#00#`, then the entries of `ws` separated by `#`, then `#01#`. -/
theorem encodeList_def (ws : List (List Symbol)) :
    encodeList ws =
      [Symbol.sep, .zero, .zero, .sep] ++ [Symbol.sep].intercalate ws ++
        [.sep, .zero, .one, .sep] := by
  rw [encodeList]

section Players

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- **Players in order.** The players listed in the fixed order on `I`.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§3.2, Remark 1)][dima2023computationally]. -/
def playerList : List I :=
  (Finset.univ : Finset I).sort

/-- `playerList` lists the players of `I` in increasing order. -/
theorem playerList_def : playerList (I := I) = (Finset.univ : Finset I).sort := by
  rw [playerList]

/-- **Index of a player.** The position of a player in the fixed order on `I`, counted from
`0`.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§3.2, Remark 1)][dima2023computationally]. -/
def playerIndex (a : I) : ℕ :=
  (playerList (I := I)).idxOf a

/-- `playerIndex a` is the position of `a` in `playerList`. -/
theorem playerIndex_def (a : I) : playerIndex a = (playerList (I := I)).idxOf a := by
  rw [playerIndex]

end Players

namespace Game

section Observations

variable {I Act PV : Type*} (M : Game I Act PV)

/-- **Least state of an observation.** The least state `q'` with `q ∼_a q'`, which represents
the observation `[q]_a` of player `a`.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§2, the observations)][dima2023computationally]. -/
def observationRep (a : I) (q : Fin M.numStates) : Fin M.numStates :=
  haveI := M.decIndist a
  (Finset.univ.filter ((M.indist a).r q)).min'
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, (M.indist a).iseqv.refl q⟩⟩

/-- The state `q` is indistinguishable for `a` from the least state of its observation, a direct
corollary of `Finset.min'_mem`. -/
theorem indist_observationRep (a : I) (q : Fin M.numStates) :
    (M.indist a).r q (M.observationRep a q) := by
  rw [observationRep]
  generalize_proofs hne
  have h := Finset.min'_mem _ hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

/-- The least state of the observation `[q]_a` is at most every state `q'` with `q ∼_a q'`, a
direct corollary of `Finset.min'_le`. -/
theorem observationRep_le (a : I) {q q' : Fin M.numStates} (h : (M.indist a).r q q') :
    M.observationRep a q ≤ q' := by
  rw [observationRep]
  apply Finset.min'_le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h

/-- **Represented observation.** An observation `[q]_a` is represented by the binary numeral of
its least state.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§2, the observations; §3.2, Remark 1)][dima2023computationally]. -/
def encodeObservation (a : I) (q : Fin M.numStates) : List Symbol :=
  binary (M.observationRep a q).val

/-- `encodeObservation a q` is the binary numeral of `observationRep a q`. -/
theorem encodeObservation_def (a : I) (q : Fin M.numStates) :
    M.encodeObservation a q = binary (M.observationRep a q).val := by
  rw [Game.encodeObservation]

end Observations

section Actions

variable {I Act PV : Type*} [LinearOrder Act] (M : Game I Act PV)

/-- **Index of an action.** The position of an action of the game among the game's actions in
the fixed order on `Act`, counted from `0`. An element of `Act` that is not an action of the game
gets the number of the game's actions.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§3.2, Remark 1)][dima2023computationally]. -/
def actionIndex (α : Act) : ℕ :=
  M.actions.sort.idxOf α

/-- `actionIndex α` is the index of `α` in the list of the game's actions in increasing order:
its position, counted from `0`, when `α` is an action of the game, and the number of the game's
actions otherwise. -/
theorem actionIndex_def (α : Act) : M.actionIndex α = M.actions.sort.idxOf α := by
  rw [Game.actionIndex]

variable [Fintype I] [LinearOrder I]

/-- **Available profiles in order.** The available action profiles at `q`, each listed as the
actions of the players in their order, in lexicographic order of these lists.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§2, Definition 2.1; §3.2, Remark 1)][dima2023computationally]; the lexicographic order follows
the ATLAS roadmap page *Model templates for computational strategies*. -/
def profiles (q : Fin M.numStates) : List (List Act) :=
  ((playerList.map fun a => (M.rep a q).sort).reverse.sections.map List.reverse)

/-- `profiles q` lists the choices of one available action per player, in player order, with the
first player's action varying slowest. -/
theorem profiles_def (q : Fin M.numStates) :
    M.profiles q =
      (playerList.map fun a => (M.rep a q).sort).reverse.sections.map List.reverse := by
  rw [Game.profiles]

/-- **Successor of a listed profile.** Let `b` be the profile that gives the player of index `i`
the entry of the list `l` at position `i`, counted from `0`, or the least action of the game when
`l` is shorter. The value is the successor `t(q, b)` when `b` is available at `q`, and the initial
state `q₀` otherwise; this fallback is a choice of this module, which the representation never
uses, since it passes only the lists of `profiles q`.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§2, Definition 2.1)][dima2023computationally]. -/
def successor (q : Fin M.numStates) (l : List Act) : Fin M.numStates :=
  let b : I → Act := fun a => l.getD (playerIndex a) (M.actions.min' M.actions_nonempty)
  if h : ∀ a, b a ∈ M.rep a q then M.trans q b h else M.initial

/-- `successor q l` is `t(q, b)` for the profile `b` read off `l` when `b` is available, and
`q₀` otherwise. -/
theorem successor_def (q : Fin M.numStates) (l : List Act) :
    M.successor q l =
      if h : ∀ a, l.getD (playerIndex a) (M.actions.min' M.actions_nonempty) ∈ M.rep a q then
        M.trans q (fun a => l.getD (playerIndex a) (M.actions.min' M.actions_nonempty)) h
      else M.initial := by
  rw [Game.successor]

end Actions

section Representation

variable {I Act : Type*} [Fintype I] [LinearOrder I] [LinearOrder Act] (M : Game I Act ℕ)

/-- **Representation of a game.** The word over `{0, 1, #}` listing, in this order, the players,
the states, the initial state, the names of the propositions used, the valuation, the actions,
the repertoires, the transitions and the observation relations. Players, states and actions
appear as the binary numerals of their indices and propositions as the binary numerals of their
names, which are natural numbers.

- The valuation lists the pairs `(p, q)` with `p` true at `q`; unlisted pairs are false.
- The repertoire table lists, for each pair `(a, q)`, the pair of the argument tuple `(a, q)`
  and the enumeration of the set `R_a(q)`.
- The transition table lists, for each state `q` and each available profile
  `(b_1, …, b_k)`, the pair of the argument tuple `(q, b_1, …, b_k)` and the one-entry tuple
  `(t(q, b))`.
- The observation relations are listed player by player, each as the set of its pairs
  `(q, q')`.

Tables list their entries in the order of their arguments, and sets and relations list their
entries, all in the lexicographic order of their index tuples.

Source: [C. Dima and W. Jamroga, *Computationally Feasible Strategies*
(§3.2, Remark 1)][dima2023computationally]; the order of the components, the natural numbers as
proposition names and the layout of the tables, sets and valuations are conventions of the ATLAS
roadmap page *Model templates for computational strategies*. Reading its "argument and value
tuples", each table entry here is the pair of an argument tuple and a value tuple: a single value
is a one-entry tuple and a set of values is its enumeration. The observation relations follow the
order on players. These readings are choices of this module. -/
def encode : List Symbol :=
  encodeList
    [ encodeList ((List.range (Fintype.card I)).map binary),
      encodeList ((List.range M.numStates).map binary),
      binary M.initial.val,
      encodeList (M.props.sort.map binary),
      encodeList (M.props.sort.flatMap fun (p : ℕ) =>
        (M.val p).sort.map fun (q : Fin M.numStates) => encodeList [binary p, binary q.val]),
      encodeList ((List.range M.actions.card).map binary),
      encodeList (playerList.flatMap fun (a : I) =>
        (List.finRange M.numStates).map fun (q : Fin M.numStates) =>
          encodeList [encodeList [binary (playerIndex a), binary q.val],
            encodeList ((M.rep a q).sort.map fun α => binary (M.actionIndex α))]),
      encodeList ((List.finRange M.numStates).flatMap fun (q : Fin M.numStates) =>
        (M.profiles q).map fun (l : List Act) =>
          encodeList [encodeList (binary q.val :: l.map fun α => binary (M.actionIndex α)),
            encodeList [binary (M.successor q l).val]]),
      encodeList (playerList.map fun (a : I) =>
        haveI := M.decIndist a
        encodeList ((List.finRange M.numStates).flatMap fun (q : Fin M.numStates) =>
          ((List.finRange M.numStates).filter fun q' => decide ((M.indist a).r q q')).map
            fun (q' : Fin M.numStates) => encodeList [binary q.val, binary q'.val])) ]

/-- `encode` lists the nine components of the representation of the game, in their order. -/
theorem encode_def : M.encode =
    encodeList
      [ encodeList ((List.range (Fintype.card I)).map binary),
        encodeList ((List.range M.numStates).map binary),
        binary M.initial.val,
        encodeList (M.props.sort.map binary),
        encodeList (M.props.sort.flatMap fun (p : ℕ) =>
          (M.val p).sort.map fun (q : Fin M.numStates) => encodeList [binary p, binary q.val]),
        encodeList ((List.range M.actions.card).map binary),
        encodeList (playerList.flatMap fun (a : I) =>
          (List.finRange M.numStates).map fun (q : Fin M.numStates) =>
            encodeList [encodeList [binary (playerIndex a), binary q.val],
              encodeList ((M.rep a q).sort.map fun α => binary (M.actionIndex α))]),
        encodeList ((List.finRange M.numStates).flatMap fun (q : Fin M.numStates) =>
          (M.profiles q).map fun (l : List Act) =>
            encodeList [encodeList (binary q.val :: l.map fun α => binary (M.actionIndex α)),
              encodeList [binary (M.successor q l).val]]),
        encodeList (playerList.map fun (a : I) =>
          haveI := M.decIndist a
          encodeList ((List.finRange M.numStates).flatMap fun (q : Fin M.numStates) =>
            ((List.finRange M.numStates).filter fun q' => decide ((M.indist a).r q q')).map
              fun (q' : Fin M.numStates) => encodeList [binary q.val, binary q'.val])) ] := by
  rw [Game.encode]

end Representation

end Game

end Cslib.Logic.ComputationalStrategies
