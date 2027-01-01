/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.CellularAcceptor
public import Mathlib.Computability.Primrec.List

/-!
# Encoded cellular automata with communication functions

A `Cslib.Computability.CellularAcceptor` carries its sets of accepting and input states as sets
and its communication and transition functions as functions, so it cannot be the input of a
computable function. `Cslib.Computability.EncodedCellularAcceptor` is a finite description of a
cellular automaton $\langle S, F, A, B, \#, b_l, b_r, \delta\rangle$ by natural numbers and lists:

* the states are $0, 1, \dots, k$, the elements of `Fin (k + 1)`, for a number $k$ given by the
  code, and the communication symbols are natural numbers;
* $F$ is given by the list of its states, and $A$ by a list of states to which the state $0$ is
  added, so that $A$ is never empty;
* $b_l$ and $b_r$ are given by lists of pairs $(s, b)$, meaning that a cell in state $s$ sends
  $b$, the first pair for $s$ applying and a state without a pair sending nothing ($\bot$);
* $\delta$ is given by a list of entries $((x, s, y), t)$, "$\delta(x, s, y) = t$", where a
  received symbol is coded by a natural number ($\#$ by $0$, $\bot$ by $1$ and a message $b$ by
  $b + 2$), the first matching entry applying, a target $t$ being read modulo $k + 1$, and the
  state not changing without a matching entry.

To describe an automaton whose states are $0, \dots, k$, with $0$ an input symbol, and whose
communication symbols are natural numbers, a code lists its accepting and input states, the pairs
$(s, b)$ with $b_l(s) = b \ne \bot$ and those with $b_r(s) = b \ne \bot$, and the values of
$\delta$ on the received symbols that can occur in a computation: $\#$, $\bot$ and the messages
that some state sends.

## Main definitions

* `EncodedCellularAcceptor`: the codes, with their `Primcodable` structure.
* `EncodedCellularAcceptor.lineSymbolCode`: the coding of received symbols by natural numbers.
* `EncodedCellularAcceptor.toCellularAcceptor`: the cellular automaton a code describes.
-/

@[expose] public section

namespace Cslib.Computability

/-- **Encoded cellular automaton.** A finite description of a cellular automaton with
communication functions by natural numbers: a number $k$, its states being $0, \dots, k$; a list
of accepting states; a list of input states, the state $0$ being an input state as well; lists of
pairs $(s, b)$, meaning that a cell in state $s$ sends the message $b \in \mathbb{N}$ to its left
neighbor, and to its right neighbor; and a list of transition entries $((x, s, y), t)$, meaning
that a cell in state $s$ receiving the symbols coded by $x$ from the left and $y$ from the right
takes the state $t$ (read modulo $k + 1$). -/
structure EncodedCellularAcceptor where
  /-- The largest state $k$: the states are $0, \dots, k$. -/
  lastState : ℕ
  /-- The accepting states. -/
  accept : List ℕ
  /-- The input states besides $0$, which is always an input state. -/
  input : List ℕ
  /-- The pairs $(s, b)$: a cell in state $s$ sends $b$ to its left neighbor. The first pair for
  $s$ applies; without one, nothing is sent. -/
  left : List (ℕ × ℕ)
  /-- The pairs $(s, b)$: a cell in state $s$ sends $b$ to its right neighbor. The first pair for
  $s$ applies; without one, nothing is sent. -/
  right : List (ℕ × ℕ)
  /-- The transition entries $((x, s, y), t)$: a cell in state $s$ receiving the symbols coded by
  $x$ from the left and $y$ from the right takes the state $t$, read modulo $k + 1$. The first
  matching entry applies; without one, the state does not change. -/
  delta : List ((ℕ × ℕ × ℕ) × ℕ)

namespace EncodedCellularAcceptor

/-- **Encoded cellular automata as tuples.** Sending an encoded cellular automaton to the tuple of
its largest state, its lists of accepting and input states, its two lists of sending pairs and
its list of transition entries is an equivalence (a bijection with explicit inverse). -/
def equivProd : EncodedCellularAcceptor ≃
    ℕ × List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ((ℕ × ℕ × ℕ) × ℕ) where
  toFun c := (c.lastState, c.accept, c.input, c.left, c.right, c.delta)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Primitive recursive encoding.** Encoded cellular automata inherit a primitive recursive
encoding from the tuple of their largest state and their five lists, through `equivProd`. -/
instance instPrimcodable : Primcodable EncodedCellularAcceptor :=
  Primcodable.ofEquiv _ equivProd

/-- **Coding of received symbols.** A symbol that a cell receives, when the communication symbols
are natural numbers, is coded by a natural number: the boundary symbol $\#$ by $0$, no message
($\bot$) by $1$ and a message $b \in \mathbb{N}$ by $b + 2$. -/
def lineSymbolCode : CellularAcceptor.LineSymbol ℕ → ℕ
  | .boundary => 0
  | .msg x => Option.elim x 1 (· + 2)

/-- **The cellular automaton of a code.** An encoded cellular automaton $c$ with largest state $k$
describes the cellular automaton with states $0, \dots, k$ (`Fin (k + 1)`) and communication
symbols in $\mathbb{N}$ in which: a state $s$ is accepting when it is listed as accepting in $c$;
$s$ is an input symbol when $s = 0$ or $s$ is listed as an input state in $c$; a cell in state
$s$ sends $b$ to its left neighbor ($b_l(s) = b$) when $(s, b)$ is the first pair for $s$ in the
left list of $c$, and nothing ($b_l(s) = \bot$) when there is none, and likewise $b_r$ with the
right list; and $\delta(x, s, y) = t \bmod (k + 1)$ when $((x', s, y'), t)$ is the first entry of
$c$ with $x'$ and $y'$ the codes of $x$ and $y$ (`lineSymbolCode`), and $\delta(x, s, y) = s$
when there is none. -/
def toCellularAcceptor (c : EncodedCellularAcceptor) :
    CellularAcceptor (Fin (c.lastState + 1)) ℕ where
  accept := {s | s.val ∈ c.accept}
  input := {s | s = 0 ∨ s.val ∈ c.input}
  input_nonempty := ⟨0, Or.inl rfl⟩
  bl s := Option.elim (c.left.lookup s.val) ⊥ fun b => (b : WithBot ℕ)
  br s := Option.elim (c.right.lookup s.val) ⊥ fun b => (b : WithBot ℕ)
  δ x s y := Option.elim (c.delta.lookup (lineSymbolCode x, s.val, lineSymbolCode y)) s
    fun t => Fin.ofNat (c.lastState + 1) t

end EncodedCellularAcceptor

end Cslib.Computability
