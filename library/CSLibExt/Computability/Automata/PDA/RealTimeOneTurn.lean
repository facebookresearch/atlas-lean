/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.PDA.Basic
public import CSLibExt.Computability.Decidability.ObservationConsistencyUndecidable
public import CSLibExt.Computability.Languages.ContextFree.Deterministic

/-!
# Real-time one-turn deterministic pushdown automata

Real-time pushdown automata, bottom symbols, upstrokes, downstrokes and one-turn pushdown
automata in the sense of Fernau, Wolf and Yamakami, for the pushdown automata
`Cslib.Automata.PDA`. Such an automaton replaces the top stack symbol by a list of stack symbols
whose first entry becomes the new top, and it cannot move once its stack is empty.

`EncodedPDA` is raw data for a pushdown automaton with natural numbers as states, letters and
stack symbols: declared numbers of states, letters and stack symbols and a list of transitions,
which need not stay within the declared sizes; `EncodedPDA.IsRealTimeOneTurnDPDA` enforces the
bounds.

## Main definitions

* `IsRealTime`, `IsBottomSymbol`: real-time pushdown automata and bottom symbols.
* `Upstroke`, `Downstroke`, `IsOneTurnOnAccepted`: upstrokes, downstrokes and pushdown automata
  that are one-turn on their accepted words.
* `EncodedPDA`, with `EncodedPDA.toPDA`, `EncodedPDA.language` and
  `EncodedPDA.IsRealTimeOneTurnDPDA`: encoded pushdown automata, their languages and the encodings
  of real-time one-turn deterministic pushdown automata.

## References

* [H. Fernau, P. Wolf and T. Yamakami, *Synchronizing deterministic push-down automata can be really
  hard* (§2 and §5)][fernau2020synchronizing]
-/

@[expose] public section

namespace Cslib.Automata.RealTimeOneTurn

open Cslib.SupervisoryControl.ObservationConsistency (acceptsByFinalState)

variable {T σ Γ : Type*}

/-- **Real-time pushdown automaton.** A pushdown automaton $M$ is real-time when it has no
$\varepsilon$-moves: from every state $q$ with every top stack symbol $\gamma$, the set of moves
of $M$ that read no input letter is empty, so every move reads a letter.

Source: [H. Fernau, P. Wolf and T. Yamakami, *Synchronizing deterministic push-down automata can be
really hard* (§2, p. 33:3)][fernau2020synchronizing] (not read; unverified). -/
def IsRealTime (M : PDA T σ Γ) : Prop :=
  ∀ (q : σ) (γ : Γ), M.step q none γ = ∅

/-- **Bottom symbol.** Let $M$ be a pushdown automaton with initial stack symbol $\bot$. Its moves
replace the top stack symbol $\gamma$ by a list $u$ of stack symbols whose first entry becomes the
new top, so the last entry of $u$ lies lowest. The symbol $\bot$ is a bottom symbol of $M$ when, for
every move from a state $q$ with top symbol $\gamma$ to a state $q'$ that replaces $\gamma$ by a
list $u$ in which $\bot$ occurs, $\bot$ is the last entry of $u$, it occurs nowhere else in $u$,
and $\gamma = \bot$.

Source: [H. Fernau, P. Wolf and T. Yamakami, *Synchronizing deterministic push-down automata can be
really hard* (§2, p. 33:3)][fernau2020synchronizing] (not read; unverified). -/
def IsBottomSymbol (M : PDA T σ Γ) : Prop :=
  ∀ (q q' : σ) (a : Option T) (γ : Γ) (u : List Γ), (q', u) ∈ M.step q a γ →
    M.startStack ∈ u → u.getLast? = some M.startStack ∧ M.startStack ∉ u.dropLast ∧
      γ = M.startStack

/-- **Upstroke.** For a pushdown automaton $M$, a configuration $c$ reaches a configuration $c'$
by an upstroke when $M$ computes from $c$ to $c'$ in zero or more moves none of which decreases the
height of the stack (the length of its list of symbols).

Source: [H. Fernau, P. Wolf and T. Yamakami, *Synchronizing deterministic push-down automata can be
really hard* (§5, p. 33:7)][fernau2020synchronizing] (not read; unverified). -/
def Upstroke (M : PDA T σ Γ) : PDA.Config T σ Γ → PDA.Config T σ Γ → Prop :=
  Relation.ReflTransGen fun c c' => PDA.Step M c c' ∧ c.stack.length ≤ c'.stack.length

/-- **Downstroke.** For a pushdown automaton $M$, a configuration $c$ reaches a configuration $c'$
by a downstroke when $M$ computes from $c$ to $c'$ in zero or more moves none of which increases
the height of the stack (the length of its list of symbols).

Source: [H. Fernau, P. Wolf and T. Yamakami, *Synchronizing deterministic push-down automata can be
really hard* (§5, p. 33:7)][fernau2020synchronizing] (not read; unverified). -/
def Downstroke (M : PDA T σ Γ) : PDA.Config T σ Γ → PDA.Config T σ Γ → Prop :=
  Relation.ReflTransGen fun c c' => PDA.Step M c c' ∧ c'.stack.length ≤ c.stack.length

/-- **One-turn on accepted words.** A pushdown automaton $M$ with a set $F$ of final states is
one-turn on its accepted words when each accepting configuration it reaches is reached by an
upstroke, possibly followed by a single downstroke: whenever $M$ computes from its initial
configuration on a word $w$ to a configuration that has read all of $w$ and whose state lies in
$F$, there is an intermediate configuration that the initial one reaches by an upstroke and that
reaches the final one by a downstroke. Since `Cslib.Automata.PDA.Derives` records reachability,
not a particular run, for a general $M$ this asks for some such path to each reachable accepting
configuration, which need not be the path of every run reaching it. For a real-time deterministic
$M$, the case of the wanted statement, each word has a single run, and the condition says that
the run on every accepted word is an upstroke possibly followed by a single downstroke. This
constrains only the accepting configurations, unlike
`Cslib.SupervisoryControl.ObservationConsistency.IsOneTurn`, which constrains every computation.

Source: [H. Fernau, P. Wolf and T. Yamakami, *Synchronizing deterministic push-down automata can be
really hard* (§5, p. 33:7)][fernau2020synchronizing] (not read; unverified). -/
def IsOneTurnOnAccepted (M : PDA T σ Γ) (F : Set σ) : Prop :=
  ∀ (w : List T) (c : PDA.Config T σ Γ), M.Derives (M.initConfig w) c → c.input = [] →
    c.state ∈ F → ∃ c' : PDA.Config T σ Γ, Upstroke M (M.initConfig w) c' ∧ Downstroke M c' c

/-- **Encoded pushdown automaton.** Raw data for a pushdown automaton whose states, input letters
and stack symbols are natural numbers: declared numbers $n_Q$, $n_\Sigma$ and $n_\Gamma$ of states,
input letters and stack symbols, meant for the sets $Q = \{0, \dots, n_Q - 1\}$,
$\Sigma = \{0, \dots, n_\Sigma - 1\}$ and $\Gamma = \{0, \dots, n_\Gamma - 1\}$; a list of
transitions $((q, a, \gamma), (q', u))$, meaning that in state $q$, reading the input option $a$
(a letter, or none for an $\varepsilon$-move) with top stack symbol $\gamma$, it may move to state
$q'$ and replace $\gamma$ by the list $u$, whose first entry becomes the new top; a start state, an
initial stack symbol and a list of final states. The data need not stay within the declared
sizes, so it is not necessarily an automaton on those finite sets: `EncodedPDA.toPDA` ignores
the sizes, and `EncodedPDA.IsRealTimeOneTurnDPDA` enforces the bounds. The encoding is introduced
here. -/
structure EncodedPDA where
  /-- The declared number $n_Q$ of states. -/
  numStates : ℕ
  /-- The declared number $n_\Sigma$ of input letters. -/
  numLetters : ℕ
  /-- The declared number $n_\Gamma$ of stack symbols. -/
  numStackSymbols : ℕ
  /-- The transitions `((q, a, γ), (q', u))`. -/
  trans : List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ))
  /-- The start state. -/
  start : ℕ
  /-- The initial stack symbol. -/
  startStack : ℕ
  /-- The final states. -/
  final : List ℕ

namespace EncodedPDA

/-- **Encoded pushdown automata as tuples.** The bijection between encoded pushdown automata and
the tuples of their numbers of states, letters and stack symbols, transition list, start state,
initial stack symbol and final states. The encoding is introduced here. -/
def equivProd : EncodedPDA ≃
    ℕ × ℕ × ℕ × List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ × ℕ × List ℕ where
  toFun M := (M.numStates, M.numLetters, M.numStackSymbols, M.trans, M.start, M.startStack,
    M.final)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encoded pushdown automata are coded by natural numbers through their tuple of components. -/
instance instPrimcodable : Primcodable EncodedPDA :=
  Primcodable.ofEquiv _ equivProd

/-- **Pushdown automaton of an encoding.** The pushdown automaton with states, input letters and
stack symbols in $\mathbb{N}$ whose moves from state $q$ on input option $a$ with top symbol
$\gamma$ are the pairs $(q', u)$ with $((q, a, \gamma), (q', u))$ listed in the encoding, and whose
start state and initial stack symbol are those of the encoding. The encoding is introduced here. -/
def toPDA (M : EncodedPDA) : PDA ℕ ℕ ℕ where
  step q a γ := ((M.trans.filter fun e => e.1 = ((q, a), γ)).map Prod.snd).toFinset
  start := M.start
  startStack := M.startStack

/-- **Language of an encoding.** The language $L(M)$ accepted, by final state, by the pushdown
automaton of the encoding with its listed final states: the words $w$ on which the automaton,
started in its start state with only the initial stack symbol on its stack, can read all of $w$
and reach a final state. The encoding is introduced here. -/
def language (M : EncodedPDA) : Language ℕ :=
  acceptsByFinalState M.toPDA {q | q ∈ M.final}

/-- **Encoding of a real-time one-turn deterministic pushdown automaton.** An encoding describes a
real-time one-turn deterministic pushdown automaton on its finite sets $Q$, $\Sigma$ and $\Gamma$,
with a total transition function and its initial stack symbol as a bottom symbol, when the start
state and the final states lie in $Q$ and the initial stack symbol lies in $\Gamma$; every listed
transition goes from a state of $Q$, on a letter of $\Sigma$ or no letter, with a top symbol of
$\Gamma$, to a state of $Q$, pushing symbols of $\Gamma$; every state of $Q$, letter of $\Sigma$
and top symbol of $\Gamma$ admit a move; and the pushdown automaton of the encoding is real-time,
deterministic, has its initial stack symbol as a bottom symbol and is one-turn on the words it
accepts with its final states. The encoding is introduced here. -/
def IsRealTimeOneTurnDPDA (M : EncodedPDA) : Prop :=
  M.start < M.numStates ∧ M.startStack < M.numStackSymbols ∧
    (∀ q ∈ M.final, q < M.numStates) ∧
    (∀ e ∈ M.trans, e.1.1.1 < M.numStates ∧ (∀ a ∈ e.1.1.2, a < M.numLetters) ∧
      e.1.2 < M.numStackSymbols ∧ e.2.1 < M.numStates ∧ ∀ γ ∈ e.2.2, γ < M.numStackSymbols) ∧
    (∀ q < M.numStates, ∀ a < M.numLetters, ∀ γ < M.numStackSymbols,
      (M.toPDA.step q (some a) γ).Nonempty) ∧
    IsRealTime M.toPDA ∧ M.toPDA.IsDeterministic ∧ IsBottomSymbol M.toPDA ∧
    IsOneTurnOnAccepted M.toPDA {q | q ∈ M.final}

end EncodedPDA

end Cslib.Automata.RealTimeOneTurn
