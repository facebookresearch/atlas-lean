/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.EndMarkedInput
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Fintype.Defs

/-!
# Realtime alternating one-counter automata
-/

@[expose] public section

namespace Cslib.RealtimeA1CAWanted

/-- **Existential or universal state.** The kind of a state of an alternating
automaton. -/
inductive StateKind where
  | ex : StateKind
  | univ : StateKind
deriving DecidableEq

/-- **Counter zero test.** The outcome of testing the counter: zero (`0`) or
nonzero (`±`). -/
inductive CounterTest where
  | zero : CounterTest
  | nonzero : CounterTest
deriving DecidableEq

/-- **Counter increment.** The increments `-1`, `0` and `+1` of the counter. -/
inductive CounterIncr where
  | dec : CounterIncr
  | zero : CounterIncr
  | inc : CounterIncr
deriving DecidableEq

/-- **Integer value of an increment.** The integer added to the counter by an
increment. -/
def CounterIncr.toInt : CounterIncr → Int
  | .dec => -1
  | .zero => 0
  | .inc => 1

/-- **Realtime alternating one-counter automaton.** An A1CA `(S, Σ, δ, s₁, sₐ)`
over a finite input alphabet `Σ` and a finite set `S` of states, each existential
or universal, with an initial state `s₁`, an accepting state `sₐ` and a transition
function `δ : S × Σ̃ × {0, ±} → 𝒫(S × {-1, 0, 1})`, given by finite sets since `S`
is finite. -/
structure RealtimeA1CA (Symbol S : Type*) [Fintype Symbol] [Fintype S] where
  /-- Each state is existential or universal. -/
  kind : S → StateKind
  /-- The initial state `s₁`. -/
  init : S
  /-- The accepting state `sₐ`. -/
  accept : S
  /-- `δ : S × Σ̃ × {0, ±} → 𝒫(S × {-1, 0, 1})`, as a finite set since `S`
  is finite. The third argument says whether the counter is zero or
  nonzero, and each chosen pair gives the next state and the increment
  added to the counter on that branch. -/
  trans : S → ExtSym Symbol → CounterTest → Finset (S × CounterIncr)

/-- **Zero test of a counter value.** The test outcome `0` for the counter value
`0` and `±` for any other value. -/
def counterTest (c : Int) : CounterTest :=
  if c = 0 then CounterTest.zero else CounterTest.nonzero

/-- **Acceptance by a realtime A1CA.** `a1ca_accepts A w` holds when `A` accepts
the input word `w`. The input is read once, left to right, as `⊢w⊣`
(`extendInput`), and the counter starts at `0`. The automaton spends two steps on
each symbol `σ` of `⊢w⊣`: each step, from state `s` with
counter value `c`, branches over the pairs `(s', d)` in
`A.trans s σ (counterTest c)`, moves to `s'` and adds `d.toInt` to the counter;
the counter is tested again before the second step, and the head moves to the
next symbol only after it. The computation on `w` is the tree of configurations
(state, head position, counter value) rooted at the initial state `s₁` with the
head on `⊢` and counter `0`. A leaf is true when the computation ends, after
reading `⊣`, in the accepting state `A.accept`, and false otherwise. In particular,
a branch that gets stuck early rejects, even in a universal state. An internal
node is true if and only if some child is true for an existential state
(`StateKind.ex`), or every child is true for a universal state (`StateKind.univ`).
The automaton accepts `w` when the root is true.

Source: [H. G. Demirci, M. Hirvensalo, K. Reinhardt, A. C. C. Say and A. Yakaryılmaz,
*Alternating, private alternating, and quantum alternating realtime automata*
(§§1–2) (not read; unverified)][demirci2019alternating]. -/
def a1ca_accepts {Symbol S : Type*} [Fintype Symbol] [Fintype S]
    (A : RealtimeA1CA Symbol S) (w : List Symbol) : Prop :=
  let step (σ : ExtSym Symbol) (next : S → Int → Prop) (s : S) (c : Int) : Prop :=
    let moves := A.trans s σ (counterTest c)
    let wins (p : S × CounterIncr) := next p.1 (c + p.2.toInt)
    match A.kind s with
    | .ex => ∃ p ∈ moves, wins p
    | .univ => moves.Nonempty ∧ ∀ p ∈ moves, wins p
  (extendInput w).foldr (fun σ next => step σ (step σ next))
    (fun s _ => s = A.accept) A.init 0

end Cslib.RealtimeA1CAWanted
