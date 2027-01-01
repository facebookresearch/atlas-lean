/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Set.Insert

/-!
# Deterministic Turing machines with a left end marker

A deterministic Turing machine with a left end marker has an initial state, an accepting and a
rejecting state, a tape alphabet with a left end marker and a blank symbol, and a partial transition
function that, in each step, writes a symbol, changes the state and moves the head one cell to the
left or to the right. It has no transition in its two halting states, and a transition that reads
the marker writes the marker back and moves the head to the right.

## Main definitions

* `LeftEndMarkerTuringMachine Q Γ`: the machines with states in `Q` and tape alphabet `Γ`.
* `LeftEndMarkerTuringMachine.halting T`: the set of halting states of `T`, its accepting and its
  rejecting state.

## Main statements

* `LeftEndMarkerTuringMachine.transition_eq_none_of_mem_halting`: the transition function is
  undefined in every halting state.

## References

* [E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*
  (§5.1)][duchene2020taking]
-/

public section

namespace Cslib.Computability.Machines

/-- **Deterministic Turing machine with a left end marker.** A deterministic Turing machine with a
left end marker $T = (Q, q_0, q_{\mathrm{acc}}, q_{\mathrm{rej}}, \Gamma, \natural, \beta, \delta)$,
with states in $Q$ and tape alphabet $\Gamma$, consists of an initial state $q_0 \in Q$, an
accepting state $q_{\mathrm{acc}} \in Q$, a rejecting state $q_{\mathrm{rej}} \in Q$, a left end
marker $\natural \in \Gamma$, a blank symbol $\beta \in \Gamma$ and a partial transition function
$\delta$. If $\delta(p, a) = (q, b, d)$, the machine in state $p$ reading $a$ writes $b$, enters
$q$ and moves its head one cell in the direction $d$, to the left or to the right. The transition
function is defined only in the states other than $q_{\mathrm{acc}}$ and $q_{\mathrm{rej}}$, and it
respects the marker: in every state, if $\delta(q, \natural)$ is defined, then
$\delta(q, \natural) = (r, \natural, \mathrm{right})$ for some state $r$. Here $Q$ and $\Gamma$ are
arbitrary types.

Source: introduced here, for the deterministic Turing machines of [E. Duchêne, V. Marsault,
A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games* (§5.1, pp. 14–15, and §5.4,
the paragraph after Lemma 31, p. 18, for the directions of the moves)][duchene2020taking], which
have a finite set $Q$ of states and a finite tape alphabet $\Gamma$, write the left end marker as a
dollar sign, and also have a set $\Sigma \subseteq \Gamma$ of input symbols that plays no role for
the empty input (footnote (i), p. 15). -/
structure LeftEndMarkerTuringMachine (Q Γ : Type*) where
  /-- The initial state $q_0$. -/
  start : Q
  /-- The accepting state $q_{\mathrm{acc}}$. -/
  accept : Q
  /-- The rejecting state $q_{\mathrm{rej}}$. -/
  reject : Q
  /-- The left end marker $\natural$. -/
  marker : Γ
  /-- The blank symbol $\beta$. -/
  blank : Γ
  /-- The partial transition function: `transition p a = some (q, b, d)` when the machine in state
  `p` reading `a` writes `b`, enters `q` and moves its head one cell in the direction `d`, and
  `transition p a = none` where it is undefined. -/
  transition : Q → Γ → Option (Q × Γ × Turing.Dir)
  /-- The transition function is undefined in the accepting state. -/
  transition_accept : ∀ a, transition accept a = none
  /-- The transition function is undefined in the rejecting state. -/
  transition_reject : ∀ a, transition reject a = none
  /-- The transition function respects the marker: a transition reading the marker writes the
  marker and moves the head to the right. -/
  transition_marker : ∀ {q r : Q} {b : Γ} {d : Turing.Dir},
    transition q marker = some (r, b, d) → b = marker ∧ d = Turing.Dir.right

namespace LeftEndMarkerTuringMachine

variable {Q Γ : Type*}

/-- **Halting states.** The set $F = \{q_{\mathrm{acc}}, q_{\mathrm{rej}}\}$ of halting states of
a deterministic Turing machine `T` with a left end marker: its accepting and its rejecting state.

Source: [E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite
games* (§5.1, p. 15)][duchene2020taking]. -/
def halting (T : LeftEndMarkerTuringMachine Q Γ) : Set Q :=
  {T.accept, T.reject}

/-- **Membership in the halting states.** A state `q` is a halting state of `T` exactly when it is
the accepting or the rejecting state of `T`.

Source: [E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite
games* (§5.1, p. 15)][duchene2020taking]. -/
theorem mem_halting_iff (T : LeftEndMarkerTuringMachine Q Γ) (q : Q) :
    q ∈ T.halting ↔ q = T.accept ∨ q = T.reject :=
  Iff.rfl

/-- **No transition in a halting state.** The transition function of a deterministic Turing
machine `T` with a left end marker is undefined in every halting state of `T`, on every symbol.

Source: [E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite
games* (§5.1, p. 15)][duchene2020taking]. -/
theorem transition_eq_none_of_mem_halting (T : LeftEndMarkerTuringMachine Q Γ) {q : Q}
    (hq : q ∈ T.halting) (a : Γ) : T.transition q a = none := by
  rcases (T.mem_halting_iff q).mp hq with rfl | rfl
  · exact T.transition_accept a
  · exact T.transition_reject a

end LeftEndMarkerTuringMachine

end Cslib.Computability.Machines
