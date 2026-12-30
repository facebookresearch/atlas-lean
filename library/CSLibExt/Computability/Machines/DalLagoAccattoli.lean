/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Option.Basic
public import Mathlib.Basic.Finite.Defs

/-!
# Single-tape Turing machines in the model of Dal Lago and Accattoli

A machine has one tape and one head, starts on a blank cell just left of its input, and stops in a
designated final state, with its output on the tape to the right of the head. A configuration
records the tape to the left of the head, the symbol under the head, the tape to the right of the
head and the state; a move past either end of the recorded tape reads a fresh blank.

## Main definitions

* `Machine Sym Q`: a machine with input symbols `Sym` and states `Q`; the tape symbols are
  `Option Sym`, with `none` the blank.
* `Config`, `Machine.step`, `Machine.stepN`: configurations, the successor of a configuration and
  runs of a given length.
* `Machine.initConfig`, `Machine.IsFinalFor`: the initial configuration for an input and the
  final configurations for an output.
* `Machine.ComputesInTime`: computing a function in an exact time `g`.
* `Config.size`, `Machine.ComputesInTimeSpace`: the size of a configuration and computing a
  function in time `T` and space `S`.

## Implementation notes

* The head moves are `CSLibExt.Computability.OneTapeMachine.Move`, whose `left`, `right` and
  `stay` are Dal Lago and Accattoli's $\leftarrow$, $\rightarrow$ and $\downarrow$.
* Nearby machine models do not fit. In Mathlib's `Turing.TM0` each step either writes or moves,
  and in `Cslib.Turing.SingleTapeTM` the machine halts when its transition gives no next state;
  neither has a final state. Their tapes, Mathlib's `Turing.Tape` and `Cslib.Turing.BiTape`, do
  not record trailing blanks, so neither the size of a configuration nor the condition that the
  output is exactly the tape to the right of the head can be stated on them.

## References

* [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
  Lambda-Calculus* (§5)][dallago2017encoding]
* [Y. Forster, F. Kunze and M. Roth, *The Weak Call-By-Value λ-Calculus is Reasonable for Both
  Time and Space* (§1)][forster2019weak]
-/

public section

namespace Cslib.Computability.Machines.DalLagoAccattoli

open CSLibExt.Computability.OneTapeMachine (Move)

/-- **Machine.** A machine $(\Sigma_\Box, Q, q_{in}, q_{fin}, \delta)$ has a finite alphabet `Sym`
of symbols, extended by the blank to the tape symbols $\Sigma_\Box$ = `Option Sym` (`none` is
the blank), a finite set `Q` of states with an initial state `init` and a final state `final`,
and a partial transition function `transition` from a state and a tape symbol to a new state, a
tape symbol to write and a move, defined exactly on the states other than the final one.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
structure Machine (Sym Q : Type*) [Finite Sym] [Finite Q] where
  /-- The initial state $q_{in}$. -/
  init : Q
  /-- The final state $q_{fin}$. -/
  final : Q
  /-- The partial transition function $\delta$. -/
  transition : Q → Option Sym → Option (Q × Option Sym × Move)
  /-- $\delta(q, a)$ is defined exactly when $q \ne q_{fin}$. -/
  transition_isSome_iff : ∀ q a, (transition q a).isSome ↔ q ≠ final

/-- **Configuration.** A configuration $(u, a, v, q)$: the tape `left` to the left of the head,
read from left to right, the symbol `head` under the head, the tape `right` to the right of the
head, and the state `state`.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
structure Config (Sym Q : Type*) where
  /-- The tape to the left of the head. -/
  left : List (Option Sym)
  /-- The symbol under the head. -/
  head : Option Sym
  /-- The tape to the right of the head. -/
  right : List (Option Sym)
  /-- The state. -/
  state : Q

/-- **Size of a configuration.** The number $|u| + 1 + |v|$ of tape cells that the configuration
$(u, a, v, q)$ records.

Source: the ATLAS roadmap page *Single-tape Turing machines in the model of Dal Lago and
Accattoli*. -/
def Config.size {Sym Q : Type*} (C : Config Sym Q) : ℕ :=
  C.left.length + 1 + C.right.length

namespace Config

variable {Sym Q : Type*}

/-- **Writing and moving.** The configuration that follows `C` when the head writes `b`, moves by
`d` and the state becomes `q'`: with `b` written, the head stays; or moves left onto the last
symbol `c` of the left tape, or onto a fresh blank when the left tape is empty; or moves right
onto the first symbol `c` of the right tape, or onto a fresh blank when the right tape is empty.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, the example transition, p. 9, and the proof of Lemma 5.3,
pp. 12–14)][dallago2017encoding]. -/
def move (C : Config Sym Q) (q' : Q) (b : Option Sym) : Move → Config Sym Q
  | .stay => ⟨C.left, b, C.right, q'⟩
  | .left =>
    match C.left.getLast? with
    | some c => ⟨C.left.dropLast, c, b :: C.right, q'⟩
    | none => ⟨[], none, b :: C.right, q'⟩
  | .right =>
    match C.right with
    | c :: v => ⟨C.left ++ [b], c, v, q'⟩
    | [] => ⟨C.left ++ [b], none, [], q'⟩

/-- **Unfolding moves.** A stay writes `b` and keeps both tapes.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, pp. 12–14)][dallago2017encoding]. -/
theorem move_stay (C : Config Sym Q) (q' : Q) (b : Option Sym) :
    move C q' b .stay = ⟨C.left, b, C.right, q'⟩ := by
  rw [move]

/-- **Unfolding moves.** A move to the left from the left tape $u_0 c$ reads $c$ and puts the
written `b` in front of the right tape.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
theorem move_left_append (u₀ : List (Option Sym)) (c a : Option Sym) (v : List (Option Sym))
    (q q' : Q) (b : Option Sym) :
    move ⟨u₀ ++ [c], a, v, q⟩ q' b .left = ⟨u₀, c, b :: v, q'⟩ := by
  rw [move]
  simp

/-- **Unfolding moves.** A move to the left from an empty left tape reads a fresh blank.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
theorem move_left_nil (a : Option Sym) (v : List (Option Sym)) (q q' : Q) (b : Option Sym) :
    move ⟨[], a, v, q⟩ q' b .left = ⟨[], none, b :: v, q'⟩ := by
  rw [move]
  rfl

/-- **Unfolding moves.** A move to the right onto the right tape $c v_0$ reads $c$ and appends
the written `b` to the left tape.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, pp. 12–14)][dallago2017encoding]. -/
theorem move_right_cons (u : List (Option Sym)) (a c : Option Sym) (v₀ : List (Option Sym))
    (q q' : Q) (b : Option Sym) :
    move ⟨u, a, c :: v₀, q⟩ q' b .right = ⟨u ++ [b], c, v₀, q'⟩ := by
  rw [move]

/-- **Unfolding moves.** A move to the right from an empty right tape reads a fresh blank.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, pp. 12–14)][dallago2017encoding]. -/
theorem move_right_nil (u : List (Option Sym)) (a : Option Sym) (q q' : Q)
    (b : Option Sym) :
    move ⟨u, a, [], q⟩ q' b .right = ⟨u ++ [b], none, [], q'⟩ := by
  rw [move]

end Config

namespace Machine

variable {Sym Q : Type*} [Finite Sym] [Finite Q]

/-- **Successor of a configuration.** `M.step C` is `none` when the state of `C` is final, and
otherwise, with $\delta(q, a) = (q', b, d)$ for the state $q$ and the head symbol $a$ of `C`, the
configuration `C.move q' b d`.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
def step (M : Machine Sym Q) (C : Config Sym Q) : Option (Config Sym Q) :=
  (M.transition C.state C.head).map fun t => C.move t.1 t.2.1 t.2.2

/-- **Runs of a given length.** `M.stepN n C` is the configuration reached from `C` after exactly
`n` transitions, and `none` when the run from `C` stops at a final configuration before `n`
transitions.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
def stepN (M : Machine Sym Q) : ℕ → Config Sym Q → Option (Config Sym Q)
  | 0, C => some C
  | n + 1, C => (M.step C).bind (M.stepN n)

/-- **Initial configuration.** For an input $s \in \Sigma^*$, the configuration
$C_{in}(s) = (\varepsilon, \Box, s, q_{in})$.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
def initConfig (M : Machine Sym Q) (s : List Sym) : Config Sym Q :=
  ⟨[], none, s.map some, M.init⟩

/-- **Final configuration for an output.** `C` is a final configuration for $s \in \Sigma^*$ when
it has the form $(u, a, s, q_{fin})$ for some $u$ and $a$: its right tape is $s$ and its state is
final. Section 5 also names, on p. 9, the final configuration $(\varepsilon, \Box, s, q_{fin})$ for
$s$, with an empty left tape and a blank under the head; this predicate is the more general form
that the proof of Lemma 5.2 uses.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, the proof of Lemma 5.2, p. 11)][dallago2017encoding]. -/
def IsFinalFor (M : Machine Sym Q) (C : Config Sym Q) (s : List Sym) : Prop :=
  C.right = s.map some ∧ C.state = M.final

/-- **Computing a function in time `g`.** `M` computes $f : \Sigma^* \to \Sigma^*$ in time
$g : \mathbb N \to \mathbb N$ when, for every $s \in \Sigma^*$, the run from $C_{in}(s)$ reaches,
after exactly $g(|s|)$ transitions, a configuration that is final for $f(s)$.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
def ComputesInTime (M : Machine Sym Q) (f : List Sym → List Sym) (g : ℕ → ℕ) : Prop :=
  ∀ s, ∃ C, M.stepN (g s.length) (M.initConfig s) = some C ∧ M.IsFinalFor C (f s)

/-- **Computing a function in time `T` and space `S`.** For every $s \in \Sigma^*$, the run from
$C_{in}(s)$ reaches a configuration that is final for $f(s)$ after some number $n \le T(|s|)$ of
transitions, and each of its configurations up to that one has size at most $S(|s|)$.

Source: the ATLAS roadmap page *Single-tape Turing machines in the model of Dal Lago and
Accattoli*, which takes the bounds per input as in [Y. Forster, F. Kunze and M. Roth, *The Weak
Call-By-Value λ-Calculus is Reasonable for Both Time and Space* (§1, p. 3)][forster2019weak]. -/
def ComputesInTimeSpace (M : Machine Sym Q) (f : List Sym → List Sym) (T S : ℕ → ℕ) : Prop :=
  ∀ s, ∃ n ≤ T s.length, ∃ C, M.stepN n (M.initConfig s) = some C ∧ M.IsFinalFor C (f s) ∧
    ∀ k ≤ n, ∀ D, M.stepN k (M.initConfig s) = some D → D.size ≤ S s.length

/-- **Final configurations have no successor.** `M.step C = none` exactly when the state of `C`
is the final state; every other configuration has exactly one successor.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
theorem step_eq_none_iff (M : Machine Sym Q) (C : Config Sym Q) :
    M.step C = none ↔ C.state = M.final := by
  rw [step, Option.map_eq_none_iff, ← Option.not_isSome_iff_eq_none,
    M.transition_isSome_iff, not_not]

/-- **Unfolding the successor.** When $\delta(q, a) = (q', b, d)$ for the state and the head
symbol of `C`, the successor of `C` is `C.move q' b d`.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
theorem step_eq_some (M : Machine Sym Q) (C : Config Sym Q) {q' : Q} {b : Option Sym} {d : Move}
    (h : M.transition C.state C.head = some (q', b, d)) :
    M.step C = some (C.move q' b d) := by
  rw [step, h, Option.map_some]

/-- **Unfolding runs.** A run of length `0` stays at `C`.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
theorem stepN_zero (M : Machine Sym Q) (C : Config Sym Q) : M.stepN 0 C = some C := by
  rw [stepN]

/-- **Unfolding runs.** A run of length `n + 1` is one transition followed by a run of length `n`.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
theorem stepN_succ (M : Machine Sym Q) (n : ℕ) (C : Config Sym Q) :
    M.stepN (n + 1) C = (M.step C).bind (M.stepN n) := by
  rw [stepN]

/-- **Runs, one transition at the end.** A run of length `n + 1` is a run of length `n` followed by
one transition.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
theorem stepN_succ' (M : Machine Sym Q) (n : ℕ) (C : Config Sym Q) :
    M.stepN (n + 1) C = (M.stepN n C).bind M.step := by
  induction n generalizing C with
  | zero =>
    rw [stepN_succ, stepN_zero, Option.bind_some]
    cases M.step C with
    | none => rfl
    | some D => rw [Option.bind_some, stepN_zero]
  | succ n ih =>
    rw [stepN_succ, stepN_succ M n C]
    cases M.step C with
    | none => rfl
    | some C' => rw [Option.bind_some, Option.bind_some, ih]

/-- **The run stops exactly at a final configuration.** The run from `C` is finite, that is, some
run of some length `n` from `C` does not exist, exactly when the run from `C` reaches a
configuration in the final state.

Source: the ATLAS roadmap page *Single-tape Turing machines in the model of Dal Lago and
Accattoli*. -/
theorem exists_stepN_eq_none_iff (M : Machine Sym Q) (C : Config Sym Q) :
    (∃ n, M.stepN n C = none) ↔ ∃ n D, M.stepN n C = some D ∧ D.state = M.final := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing C with
    | zero => rw [stepN_zero] at hn; exact absurd hn (Option.some_ne_none C)
    | succ n ih =>
      rw [stepN_succ] at hn
      cases hC : M.step C with
      | none => exact ⟨0, C, stepN_zero M C, (M.step_eq_none_iff C).mp hC⟩
      | some C' =>
        rw [hC, Option.bind_some] at hn
        obtain ⟨k, D, hk, hD⟩ := ih C' hn
        exact ⟨k + 1, D, by rw [stepN_succ, hC, Option.bind_some, hk], hD⟩
  · rintro ⟨n, D, hn, hD⟩
    exact ⟨n + 1, by rw [stepN_succ', hn, Option.bind_some, (M.step_eq_none_iff D).mpr hD]⟩

/-- **Unfolding the initial configuration.** $C_{in}(s) = (\varepsilon, \Box, s, q_{in})$.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
theorem initConfig_eq (M : Machine Sym Q) (s : List Sym) :
    M.initConfig s = ⟨[], none, s.map some, M.init⟩ := by
  rw [initConfig]

/-- **Unfolding final configurations.** `C` is final for `s` exactly when its right tape is `s`
and its state is final.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 11)][dallago2017encoding]. -/
theorem isFinalFor_iff (M : Machine Sym Q) (C : Config Sym Q) (s : List Sym) :
    M.IsFinalFor C s ↔ C.right = s.map some ∧ C.state = M.final := by
  rw [IsFinalFor]

/-- **Unfolding computing in time `g`.** `M` computes `f` in time `g` exactly when, for every
input `s`, the run of length $g(|s|)$ from $C_{in}(s)$ ends in a configuration that is final for
`f s`.

Source: [U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic
Lambda-Calculus* (§5, p. 9)][dallago2017encoding]. -/
theorem computesInTime_iff (M : Machine Sym Q) (f : List Sym → List Sym) (g : ℕ → ℕ) :
    M.ComputesInTime f g ↔
      ∀ s, ∃ C, M.stepN (g s.length) (M.initConfig s) = some C ∧ M.IsFinalFor C (f s) := by
  rw [ComputesInTime]

/-- **Unfolding computing in time `T` and space `S`.** The definition, restated.

Source: the ATLAS roadmap page *Single-tape Turing machines in the model of Dal Lago and
Accattoli*. -/
theorem computesInTimeSpace_iff (M : Machine Sym Q) (f : List Sym → List Sym) (T S : ℕ → ℕ) :
    M.ComputesInTimeSpace f T S ↔ ∀ s, ∃ n ≤ T s.length, ∃ C,
      M.stepN n (M.initConfig s) = some C ∧ M.IsFinalFor C (f s) ∧
        ∀ k ≤ n, ∀ D, M.stepN k (M.initConfig s) = some D → D.size ≤ S s.length := by
  rw [ComputesInTimeSpace]

end Machine

/-- **Unfolding the size.** The size of $(u, a, v, q)$ is $|u| + 1 + |v|$.

Source: the ATLAS roadmap page *Single-tape Turing machines in the model of Dal Lago and
Accattoli*. -/
theorem Config.size_eq {Sym Q : Type*} (C : Config Sym Q) :
    C.size = C.left.length + 1 + C.right.length := by
  rw [Config.size]

end Cslib.Computability.Machines.DalLagoAccattoli
