/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Automata.Transducers.Transducer
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Finset.Basic

/-!
# Two-way finite transducers

A nondeterministic transducer scans a word between two end-markers. Its transduction
relates inputs to the accumulated outputs of finite runs ending in a final state on the
right marker, even when a further move is possible.
-/

public section

namespace Cslib.Automata

open Turing (Dir)

/-- **Transition table of a two-way finite transducer.** For a finite state set $Q$ and a
finite alphabet $A$ shared by input and output, the machine has one initial state, a set of
final states and a finite set of transitions. Each transition specifies a source state, a
scanned symbol, a direction, a target state and a word over $A$ to emit. Symbols are letters
or two distinct markers tagged by their side. At either marker the head must move inward
and the emitted word must be empty. Multiple choices and missing transitions are allowed.

Source: [T. Chen et al., *Decision procedures for path feasibility of string-manipulating
programs with complex operations* (Definitions 4.1 and 4.3)][chen2019path]
(not read; unverified). -/
structure TwoWayTransducer (Q A : Type*) [Finite Q] [Finite A] where
  /-- State at the start of the run. -/
  start : Q
  /-- States that can accept on the right marker. -/
  accept : Set Q
  /-- Letters are tagged by `inl`, markers by `inr`. -/
  transitions : Finset (Q × (A ⊕ Dir) × Dir × Q × List A)
  /-- A marker transition is silent and moves away from that end. -/
  marker : ∀ p side d q u, (p, .inr side, d, q, u) ∈ transitions → d ≠ side ∧ u = []

namespace TwoWayTransducer

variable {Q A : Type*} [Finite Q] [Finite A] (T : TwoWayTransducer Q A)

/-- **Runs of a two-way finite transducer.** On an input $w$ of length $n$, a finite run
reaches state $q$ at position $i$ with accumulated output $v$. Positions $0$ and $n+1$
hold the left and right markers; positions $1$ through $n$ hold the letters in order.
The run begins in the initial state at position $0$ with empty output. Each step takes a
transition for the current state and scanned symbol, moves one cell in its direction,
enters its target state and appends its output word. Runs need not be maximal.

Source: [T. Chen et al., *Decision procedures for path feasibility of string-manipulating
programs with complex operations* (runs following Definition 4.3)][chen2019path]
(not read; unverified). -/
inductive Run (w : List A) : Q → Fin (w.length + 2) → List A → Prop where
  | init : Run w T.start 0 []
  | step {p q : Q} {i j : Fin (w.length + 2)} {v u : List A} {a : A ⊕ Dir} {d : Dir}
      (prev : Run w p i v)
      (read : ([Sum.inr Dir.left] ++ w.map Sum.inl ++ [.inr Dir.right])[i.val]? = some a)
      (edge : (p, a, d, q, u) ∈ T.transitions)
      (move : if d = .left then i.val = j.val + 1 else j.val = i.val + 1) :
      Run w q j (v ++ u)

/-- **Transduction of a two-way finite transducer.** A pair of words $(w,v)$ over the same
finite alphabet belongs to the relation if some run from the initial state on the left marker
of $w$ ends in a final state on the right marker with output $v$. The output concatenates
transition words in order. The last configuration may still have outgoing transitions.

Source: [T. Chen et al., *Decision procedures for path feasibility of string-manipulating
programs with complex operations* (transductions following Definition 4.3)][chen2019path]
(not read; unverified). -/
def transduction : Set (List A × List A) :=
  {x | ∃ q ∈ T.accept, T.Run x.1 q (Fin.last (x.1.length + 1)) x.2}

lemma mem_transduction_iff {w v : List A} :
    (w, v) ∈ T.transduction ↔ ∃ q ∈ T.accept, T.Run w q (Fin.last (w.length + 1)) v :=
  Iff.rfl

/-- **Translation by a two-way finite transducer.** The translation predicate on two words
is membership of the input-output pair in the machine's transduction. -/
instance instTransducer : Transducer (TwoWayTransducer Q A) A A where
  Translates M w v := (w, v) ∈ M.transduction

end TwoWayTransducer

end Cslib.Automata
