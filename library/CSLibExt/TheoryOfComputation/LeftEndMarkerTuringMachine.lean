/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Turing machines with a left-end marker and their computation from the empty tape

A Turing machine with a left-end marker has finitely many states, among them an initial state and
a halt state, a finite tape alphabet with a blank, and a transition function that, in a state
other than the halt state, reads the marker `▷` of the leftmost cell or a tape symbol and either
writes a tape symbol or moves the head one cell to the left or to the right, changing the state.
At the marker the machine moves right. A configuration is a sequence of cell contents, in which
exactly one cell, the active cell, also holds the current state. This module defines these
machines, their configurations, the successor of a configuration, the computation from the
empty tape and halting with empty input.

## Main definitions

* `Machine`: Turing machines with a left-end marker.
* `Cell`, `IsConfiguration`: cell contents and configurations.
* `successor`: the configuration after one step.
* `initial`, `computation`: the computation with empty input.
* `HaltsOnEmpty`, `DivergesOnEmpty`: halting and diverging with empty input.

## Implementation notes

* Cell `0` is the leftmost cell. A configuration is a map `ℕ → Cell Q S`; its active cell holds
  the current state together with the marker (`none`) or a tape symbol (`some s`).
* `successor` is total: it leaves `C` unchanged when the first cell holding a state holds the halt
  state, or when no cell holds a state. So `computation M n` is the computation's `C_n` for every
  `n < H`, and from the halting configuration on the sequence stays constant.
* Nearby machine models do not fit. Mathlib's `Turing.TM0` machines and CSLib's
  `Cslib.Turing.SingleTapeTM` run on two-way infinite tapes (`Turing.Tape`, `Cslib.Turing.BiTape`)
  without a left-end marker, and stop when no transition or no next state is given.
  `CSLibExt.Computability.OneTapeMachine` uses a two-sided integer-indexed tape with states in
  `Fin`. `Cslib.Computability.EndStateTuringMachine` has a transition at every state. None has a
  right-infinite tape whose leftmost cell holds a marker that the machine never overwrites or
  passes.

## References

* [D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev,
  *Horn Fragments of the Halpern-Shoham Interval Temporal Logic (Technical
  Report)*][bresolin2017hornArxiv]
-/

@[expose] public section

namespace Cslib.LeftEndMarkerTuringMachine

variable {Q S : Type*}

/-- **What a transition does.** A transition writes a tape symbol in the scanned cell, or moves
the head one cell to the left, or one cell to the right.

Source: [D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and
M. Zakharyaschev, *Horn Fragments of the Halpern-Shoham Interval Temporal Logic (Technical
Report)* (§4.2, pp. 14–15)][bresolin2017hornArxiv]. -/
inductive Action (S : Type*) where
  /-- Replace the scanned symbol by the given tape symbol. -/
  | write : S → Action S
  /-- Move the head one cell to the left (`l`). -/
  | left : Action S
  /-- Move the head one cell to the right (`r`). -/
  | right : Action S

/-- **Turing machines with a left-end marker.** A machine has a finite set `Q` of states with an
initial state and a halt state, a finite tape alphabet `S` with a blank, and a transition
function. In a state other than the halt state, reading `none`, the marker `▷` of the leftmost
cell, or a tape symbol `some s`, the transition function gives the next state and what the
machine does. At the marker the machine moves right.

Source: [D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and
M. Zakharyaschev, *Horn Fragments of the Halpern-Shoham Interval Temporal Logic (Technical
Report)* (§4.2, pp. 14–15)][bresolin2017hornArxiv]. -/
structure Machine (Q S : Type*) where
  /-- There are finitely many states. -/
  finite_states : Finite Q
  /-- The tape alphabet is finite. -/
  finite_symbols : Finite S
  /-- The initial state `q₀`. -/
  init : Q
  /-- The halt state `q_f`. -/
  halt : Q
  /-- The blank symbol `⊔`. -/
  blank : S
  /-- The transition function, on the states other than the halt state. -/
  transition : {q : Q // q ≠ halt} → Option S → Q × Action S
  /-- At the marker the machine moves right. -/
  marker_right : ∀ q, (transition q none).2 = Action.right

/-- **Cell contents.** A cell holds the marker `▷`, a tape symbol, or, when it is the active cell,
a state together with the marker (`none`) or a tape symbol (`some s`).

Source: [D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and
M. Zakharyaschev, *Horn Fragments of the Halpern-Shoham Interval Temporal Logic (Technical
Report)* (§4.2, pp. 14–15)][bresolin2017hornArxiv]. -/
inductive Cell (Q S : Type*) where
  /-- The marker `▷` of the leftmost cell. -/
  | marker : Cell Q S
  /-- A tape symbol. -/
  | symbol : S → Cell Q S
  /-- The active cell: the current state with the marker (`none`) or a tape symbol. -/
  | active : Q → Option S → Cell Q S

/-- The state held by a cell, if it is active.

Source: derived here. -/
def Cell.state? : Cell Q S → Option Q
  | .active q _ => some q
  | _ => none

/-- The content of a cell that the head enters in state `q`.

Source: derived here. -/
def Cell.enter (q : Q) : Cell Q S → Cell Q S
  | .marker => .active q none
  | .symbol s => .active q (some s)
  | .active _ s => .active q s

/-- The content left in a cell when the head leaves it, having scanned the marker (`none`) or a
tape symbol (`some s`) there.

Source: derived here. -/
def Cell.leave : Option S → Cell Q S
  | none => .marker
  | some s => .symbol s

/-- **Configurations.** A configuration of `M` is a sequence of cell contents, indexed from `0`,
in which every cell from some point on holds the blank, and either cell `0` holds the marker,
exactly one cell `i ≥ 1` holds a state with a tape symbol and every other cell `j ≥ 1` holds a
tape symbol, or cell `0` holds a state with the marker and every cell `j ≥ 1` holds a tape
symbol.

Source: [D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and
M. Zakharyaschev, *Horn Fragments of the Halpern-Shoham Interval Temporal Logic (Technical
Report)* (§4.2, pp. 14–15)][bresolin2017hornArxiv]. -/
def IsConfiguration (M : Machine Q S) (C : ℕ → Cell Q S) : Prop :=
  (∃ N, ∀ m, N ≤ m → C m = .symbol M.blank) ∧
    ((C 0 = .marker ∧ ∃ i, 1 ≤ i ∧ (∃ q s, C i = .active q (some s)) ∧
        ∀ j, 1 ≤ j → j ≠ i → ∃ s, C j = .symbol s) ∨
      ((∃ q, C 0 = .active q none) ∧ ∀ j, 1 ≤ j → ∃ s, C j = .symbol s))

open Classical in
/-- **The successor of a configuration.** Let `i` be the first cell of `C` holding a state, say
`q` together with the content `s` of the scanned cell. If `q` is not the halt state, the successor
agrees with `C` except at these cells: if the transition writes `s'`, cell `i` holds `q'` with
`s'`; if it moves left, cell `i` holds `s` again and cell `i - 1` holds `q'` with its former
content; if it moves right, cell `i` holds `s` again and cell `i + 1` holds `q'` with its former
content, where `q'` is the new state. If `q` is the halt state, or no cell holds a state, the
successor is `C` itself.

Source: the ATLAS roadmap page *Turing machines with a left-end marker and their computation from
the empty tape*, which spells out the successor of the three kinds of transitions of
[D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev,
*Horn Fragments of the Halpern-Shoham Interval Temporal Logic (Technical Report)*
(§4.2, pp. 14–15)][bresolin2017hornArxiv]. -/
noncomputable def successor (M : Machine Q S) (C : ℕ → Cell Q S) : ℕ → Cell Q S :=
  if h : ∃ i, (C i).state?.isSome then
    match C (Nat.find h) with
    | .active q s =>
      if hq : q = M.halt then C
      else
        match M.transition ⟨q, hq⟩ s with
        | (q', .write s') => Function.update C (Nat.find h) (.active q' (some s'))
        | (q', .left) =>
          Function.update (Function.update C (Nat.find h) (Cell.leave s)) (Nat.find h - 1)
            ((C (Nat.find h - 1)).enter q')
        | (q', .right) =>
          Function.update (Function.update C (Nat.find h) (Cell.leave s)) (Nat.find h + 1)
            ((C (Nat.find h + 1)).enter q')
    | _ => C
  else C

/-- **The initial configuration.** Cell `0` holds the initial state with the marker, and every
other cell holds the blank.

Source: [D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and
M. Zakharyaschev, *Horn Fragments of the Halpern-Shoham Interval Temporal Logic (Technical
Report)* (§4.2, pp. 14–15)][bresolin2017hornArxiv]. -/
def initial (M : Machine Q S) (m : ℕ) : Cell Q S :=
  if m = 0 then .active M.init none else .symbol M.blank

/-- **The computation with empty input.** `computation M n` is the configuration `C_n`: `C_0` is
the initial configuration and `C_{n+1}` is the successor of `C_n`.

Source: [D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and
M. Zakharyaschev, *Horn Fragments of the Halpern-Shoham Interval Temporal Logic (Technical
Report)* (§4.2, pp. 14–15)][bresolin2017hornArxiv]. -/
noncomputable def computation (M : Machine Q S) (n : ℕ) : ℕ → Cell Q S :=
  (successor M)^[n] (initial M)

/-- **Halting with empty input.** `M` halts with empty input when, for some `n`, some cell of the
configuration `C_n` of `computation M` holds the halt state.

Source: [D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and
M. Zakharyaschev, *Horn Fragments of the Halpern-Shoham Interval Temporal Logic (Technical
Report)* (§4.2, pp. 14–15)][bresolin2017hornArxiv]. -/
def HaltsOnEmpty (M : Machine Q S) : Prop :=
  ∃ n m s, computation M n m = .active M.halt s

/-- **Diverging with empty input.** `M` diverges with empty input when it does not halt with
empty input.

Source: [D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and
M. Zakharyaschev, *Horn Fragments of the Halpern-Shoham Interval Temporal Logic (Technical
Report)* (§4.2, pp. 14–15)][bresolin2017hornArxiv]. -/
def DivergesOnEmpty (M : Machine Q S) : Prop :=
  ¬ HaltsOnEmpty M

end Cslib.LeftEndMarkerTuringMachine
