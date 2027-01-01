/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Two-way generalized sequential machines
-/
module

public import Cslib.Computability.Automata.Transducers.Transducer
public import CSLibExt.Computability.Decidability.MultiHeadAutomaton
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation

/-!
# Two-way generalized sequential machines

A two-way generalized sequential machine (2gsm), or two-way finite state transducer, is a finite
state device with a read-only input tape, on which its head moves in both directions, and a
one-way output tape. On an input word $w = \sigma_1 \cdots \sigma_n$ the tape holds
$\vdash \sigma_1 \cdots \sigma_n \dashv$ between two end-markers, at the positions
$0, 1, \dots, n + 1$. Each instruction $(p, t, q_1, \alpha_1, \mu_1, q_0, \alpha_0, \mu_0)$ of the
machine applies in the state $p$: if the symbol under the head is $t$, the machine goes to the state
$q_1$, appends the word $\alpha_1$ to its output and moves its head by $\mu_1 \in \{-1, 0, +1\}$,
and otherwise it does the same with $(q_0, \alpha_0, \mu_0)$; the head never leaves the tape. A
computation starts in the initial state with the head on $\vdash$, and the machine translates $w$
to $z$ when some computation reaches the final state, from which no instruction starts, having
written $z$. A 2gsm is deterministic when each state has at most one instruction, and
$\mathrm{2DGSM}$ is the family of string transductions realized by deterministic 2gsm's.

## Main definitions

* `TwoWayGSM State In Out`: a 2gsm with states `State`, input alphabet `In` and output alphabet
  `Out`, with its instructions `TwoWayGSM.Instruction` and its configurations `TwoWayGSM.Config`.
* `TwoWayGSM.Step`: one step of a 2gsm on an input word.
* `TwoWayGSM.Translates`, `TwoWayGSM.transduction`: the string transduction realized by a 2gsm;
  it is also its translation as a `Cslib.Automata.Transducer`.
* `TwoWayGSM.IsDeterministic`: each state has at most one instruction.
* `IsTwoWayDGSMTransduction m`: the string transduction `m` is in $\mathrm{2DGSM}$.

## Main results

* `TwoWayGSM.IsDeterministic.functional`: a deterministic 2gsm translates each input word to at
  most one output word.
* `isTwoWayDGSMTransduction_append_self`: over a finite alphabet, the transduction $w \mapsto ww$
  is in $\mathrm{2DGSM}$.

## Conventions

The tape $\vdash w \dashv$ and its symbols are those of main's multi-head automata
(`Cslib.Automata.MultiHeadAutomaton.tape`, `Cslib.Automata.HeadSymbol`). Head moves are
`SignType`s, as in upstream's two-way automata (`Cslib.Automata.TwoWayNA`); head positions are
natural numbers, and a move that would leave the tape blocks the computation. The
instructions form a `Finset`; finiteness of the set of states is required in
`IsTwoWayDGSMTransduction`. Alphabets are arbitrary types, finite in the source.

The two-way finite transducers of `Cslib.Automata.TwoWayTransducer` are another model: one
alphabet for input and output, no stationary moves, silent moves away from the end-markers, and
acceptance in a final state on the right end-marker. The machines here follow the source of
$\mathrm{2DGSM}$ instead: separate input and output alphabets, instructions with an alternative
for a failed test, outputs and stationary moves anywhere, acceptance by reaching the final state,
and determinism as one instruction per state.

## References

* J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite state
  transducers*, Leiden University technical report 98-13 (1998), arXiv:cs/9906007, Section 2
  (two-way machines and the 2gsm).
-/

public section

namespace Cslib.Automata

universe v

variable {State In Out : Type*}

namespace MultiHeadAutomaton

variable {In : Type*}

/-- The position `0` of the tape `⊢ w ⊣` holds the left end-marker. -/
theorem getElem?_tape_zero (w : List In) : (tape w)[0]? = some .leftEnd := by
  rw [tape]
  rfl

/-- For `i < |w|`, the position `i + 1` of the tape `⊢ w ⊣` holds the letter `w[i]`. -/
theorem getElem?_tape_succ (w : List In) {i : ℕ} (hi : i < w.length) :
    (tape w)[i + 1]? = some (.letter w[i]) := by
  rw [tape, List.getElem?_cons_succ, List.getElem?_append_left (by simpa using hi),
    List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- The position `|w| + 1` of the tape `⊢ w ⊣` holds the right end-marker. -/
theorem getElem?_tape_length_succ (w : List In) :
    (tape w)[w.length + 1]? = some .rightEnd := by
  rw [tape, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
  simp

end MultiHeadAutomaton

open MultiHeadAutomaton (tape getElem?_tape_zero getElem?_tape_succ getElem?_tape_length_succ)

namespace TwoWayGSM

/-- **Instruction of a 2gsm.** An instruction $(p, t, q_1, \alpha_1, \mu_1, q_0, \alpha_0, \mu_0)$
of a 2gsm with states $Q$, input alphabet $\Sigma_1$ and output alphabet $\Sigma_2$: the present
state $p \in Q$, the tested symbol $t \in \Sigma_1 \cup \{\vdash, \dashv\}$ (a `HeadSymbol`: an
input letter or one of the end-markers), and, for each outcome
of the test, a new state $q_i \in Q$, a word $\alpha_i \in \Sigma_2^*$ to append to the output and a
head move $\mu_i \in \{-1, 0, +1\}$; the triple with index $1$ applies when $t$ is read.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 2
(the instructions of a two-way machine and of a 2gsm), where the set of states and the alphabets
are finite; here they are arbitrary types. -/
structure Instruction (State In Out : Type*) where
  /-- The present state $p$. -/
  source : State
  /-- The tested symbol $t$. -/
  test : HeadSymbol In
  /-- The new state $q_1$ when $t$ is read. -/
  stateIf : State
  /-- The output word $\alpha_1$ when $t$ is read. -/
  outputIf : List Out
  /-- The head move $\mu_1$ when $t$ is read. -/
  moveIf : SignType
  /-- The new state $q_0$ when $t$ is not read. -/
  stateElse : State
  /-- The output word $\alpha_0$ when $t$ is not read. -/
  outputElse : List Out
  /-- The head move $\mu_0$ when $t$ is not read. -/
  moveElse : SignType
  deriving DecidableEq

end TwoWayGSM

/-- **Two-way generalized sequential machine.** A 2gsm
$M = (Q, \Sigma_1, \Sigma_2, \delta, q_{in}, q_f)$ with states $Q$, input alphabet $\Sigma_1$ and
output alphabet $\Sigma_2$: a finite set $\delta$ of instructions
$(p, t, q_1, \alpha_1, \mu_1, q_0, \alpha_0, \mu_0)$ (a present state $p$, a tested symbol $t$, and
for each outcome of the test a new state, an output word and a head move; see
`TwoWayGSM.Instruction`), an initial state $q_{in}$ and a final state $q_f$, where no instruction
starts in $q_f$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 2
(the two-way machine $M = (Q, \Sigma_1, \Sigma_2, \delta, q_{in}, q_f)$ and its instantiation, the
2gsm), where $Q$, $\Sigma_1$ and $\Sigma_2$ are finite; here they are arbitrary types, and the
family $\mathrm{2DGSM}$ asks for finitely many states. -/
structure TwoWayGSM (State In Out : Type*) where
  /-- The finite set $\delta$ of instructions. -/
  instructions : Finset (TwoWayGSM.Instruction State In Out)
  /-- The initial state $q_{in}$. -/
  initial : State
  /-- The final state $q_f$. -/
  final : State
  /-- No instruction starts in the final state. -/
  source_ne_final : ∀ ι ∈ instructions, ι.source ≠ final

namespace TwoWayGSM

/-- **Configuration of a 2gsm.** A configuration of a 2gsm during a computation on a fixed input:
its present state, the position of its input head on the tape $\vdash w \dashv$, and the word
written so far on its output tape.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 2
(the computations of a two-way machine); configurations are made explicit here. -/
structure Config (State Out : Type*) where
  /-- The present state. -/
  state : State
  /-- The position of the input head. -/
  pos : ℕ
  /-- The word written so far on the output tape. -/
  output : List Out

/-- **Step of a 2gsm.** On the input word $w$, a 2gsm $M$ goes in one step from the configuration
$c$, in state $p$ with its head on position $i$, to the configuration $d$ when some instruction
$(p, t, q_1, \alpha_1, \mu_1, q_0, \alpha_0, \mu_0)$ of $M$ starts in $p$ and, for the outcome
$k \in \{1, 0\}$ of the test whether the symbol at position $i$ of $\vdash w \dashv$ is $t$, the
configuration $d$ is in state $q_k$, has its head on position $i + \mu_k$, which lies on the tape,
and has the output $\alpha_k$ appended to that of $c$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 2
(executing an instruction of a 2gsm). -/
def Step (M : TwoWayGSM State In Out) (w : List In) (c d : Config State Out) : Prop :=
  ∃ ι ∈ M.instructions, ι.source = c.state ∧ ∃ s, (tape w)[c.pos]? = some s ∧
    ((s = ι.test ∧ d.state = ι.stateIf ∧ (d.pos : ℤ) = c.pos + ι.moveIf.cast ∧
        d.output = c.output ++ ι.outputIf) ∨
      (s ≠ ι.test ∧ d.state = ι.stateElse ∧ (d.pos : ℤ) = c.pos + ι.moveElse.cast ∧
        d.output = c.output ++ ι.outputElse)) ∧
    d.pos ≤ w.length + 1

/-- **Translation by a 2gsm.** A 2gsm $M$ translates the input word $w$ to the output word $z$ when
some computation of $M$ with $\vdash w \dashv$ on its input tape, starting in the initial state with
the head on position $0$ (the left end-marker) and an empty output, ends in the final state, at
any head position, with $z$ written on the output tape.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 2
(the transduction $m$ realized by a two-way machine). -/
def Translates (M : TwoWayGSM State In Out) (w : List In) (z : List Out) : Prop :=
  ∃ i, Relation.ReflTransGen (M.Step w) ⟨M.initial, 0, []⟩ ⟨M.final, i, z⟩

/-- **String transduction realized by a 2gsm.** For a 2gsm $M$ with input alphabet $\Sigma_1$ and
output alphabet $\Sigma_2$, the string transduction $m \subseteq \Sigma_1^* \times \Sigma_2^*$
realized by $M$: the pairs $(w, z)$ such that $M$ translates $w$ to $z$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 2
(the transduction $m$ realized by a two-way machine). -/
def transduction (M : TwoWayGSM State In Out) : Set (List In × List Out) :=
  {p | M.Translates p.1 p.2}

/-- **Deterministic 2gsm.** A 2gsm is deterministic when each of its states has at most one
instruction starting in it.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 2
(deterministic two-way machines). -/
def IsDeterministic (M : TwoWayGSM State In Out) : Prop :=
  ∀ ι ∈ M.instructions, ∀ κ ∈ M.instructions, ι.source = κ.source → ι = κ

/-- The `Transducer` instance of 2gsm's whose input and output alphabets lie in the same universe:
its translation relation is `TwoWayGSM.Translates` (`TwoWayGSM.translates_iff_transducer`). -/
instance instTransducer {In Out : Type v} : Transducer (TwoWayGSM State In Out) In Out where
  Translates := TwoWayGSM.Translates

variable (M : TwoWayGSM State In Out)

/-- On the input `w`, the 2gsm `M` steps from `c` to `d` exactly when some instruction `ι` of `M`
starts in the state of `c`, the tape `⊢ w ⊣` has a symbol `s` at the head position of `c`, and
either `s = ι.test` and `d` has the state `ι.stateIf`, the head position of `c` moved by
`ι.moveIf` and the output of `c` followed by `ι.outputIf`, or `s ≠ ι.test` and `d` has the state
`ι.stateElse`, the head position moved by `ι.moveElse` and the output followed by
`ι.outputElse`; in both cases the head position of `d` is at most `|w| + 1`. -/
theorem step_iff (w : List In) (c d : Config State Out) :
    M.Step w c d ↔ ∃ ι ∈ M.instructions, ι.source = c.state ∧ ∃ s, (tape w)[c.pos]? = some s ∧
      ((s = ι.test ∧ d.state = ι.stateIf ∧ (d.pos : ℤ) = c.pos + ι.moveIf.cast ∧
          d.output = c.output ++ ι.outputIf) ∨
        (s ≠ ι.test ∧ d.state = ι.stateElse ∧ (d.pos : ℤ) = c.pos + ι.moveElse.cast ∧
          d.output = c.output ++ ι.outputElse)) ∧
      d.pos ≤ w.length + 1 := by
  rw [Step]

/-- The 2gsm `M` translates `w` to `z` exactly when, for some head position `i`, finitely many
steps of `M` on the input `w` lead from the initial state at position `0` with the empty output
to the final state at position `i` with the output `z`. -/
theorem translates_iff (w : List In) (z : List Out) :
    M.Translates w z ↔
      ∃ i, Relation.ReflTransGen (M.Step w) ⟨M.initial, 0, []⟩ ⟨M.final, i, z⟩ := by
  rw [Translates]

/-- A pair `(w, z)` belongs to the string transduction realized by `M` exactly when `M`
translates `w` to `z`. -/
theorem mem_transduction (w : List In) (z : List Out) :
    (w, z) ∈ M.transduction ↔ M.Translates w z := by
  rw [transduction]
  exact Iff.rfl

/-- A 2gsm is deterministic exactly when any two of its instructions that start in the same state
are equal. -/
theorem isDeterministic_iff :
    M.IsDeterministic ↔
      ∀ ι ∈ M.instructions, ∀ κ ∈ M.instructions, ι.source = κ.source → ι = κ := by
  rw [IsDeterministic]

/-- Through the `Transducer` instance, a 2gsm translates `w` to `z` exactly when it does so in the
sense of `TwoWayGSM.Translates`. -/
theorem translates_iff_transducer {In Out : Type v} (M : TwoWayGSM State In Out) (w : List In)
    (z : List Out) : Transducer.Translates M w z ↔ M.Translates w z :=
  Iff.rfl

/-- On every input, no step of a 2gsm starts from a configuration in the final state. -/
theorem not_step_of_state_eq_final {w : List In} {c d : Config State Out}
    (hc : c.state = M.final) : ¬ M.Step w c d := by
  rintro ⟨ι, hι, hsrc, -⟩
  exact M.source_ne_final ι hι (hsrc.trans hc)

/-- In a deterministic 2gsm, on every input, each configuration has at most one successor: the
step relation is right-unique. -/
theorem IsDeterministic.step_right_unique {M : TwoWayGSM State In Out} (hM : M.IsDeterministic)
    (w : List In) : Relator.RightUnique (M.Step w) := by
  rintro c ⟨q, i, z⟩ ⟨q', i', z'⟩ ⟨ι, hι, hsrc, s, hs, hd, -⟩ ⟨κ, hκ, hsrc', s', hs', hd', -⟩
  obtain rfl : ι = κ := hM ι hι κ hκ (hsrc.trans hsrc'.symm)
  obtain rfl : s = s' := Option.some_injective _ (hs.symm.trans hs')
  simp only [Config.mk.injEq]
  rcases hd with ⟨ht, h₁, h₂, h₃⟩ | ⟨ht, h₁, h₂, h₃⟩ <;>
    rcases hd' with ⟨ht', h₁', h₂', h₃'⟩ | ⟨ht', h₁', h₂', h₃'⟩ <;>
    dsimp only at h₁ h₂ h₃ h₁' h₂' h₃'
  · exact ⟨h₁.trans h₁'.symm, by omega, h₃.trans h₃'.symm⟩
  · exact absurd ht ht'
  · exact absurd ht' ht
  · exact ⟨h₁.trans h₁'.symm, by omega, h₃.trans h₃'.symm⟩

/-- **A deterministic 2gsm realizes a partial function.** If a deterministic 2gsm translates an
input word $w$ to the output words $z$ and $z'$, then $z = z'$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 2
(the transduction realized by a deterministic two-way machine is a partial function). -/
theorem IsDeterministic.functional {M : TwoWayGSM State In Out} (hM : M.IsDeterministic)
    {w : List In} {z z' : List Out} (h : M.Translates w z) (h' : M.Translates w z') : z = z' := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨i', hi'⟩ := h'
  have key : ∀ {c d : Config State Out}, c.state = M.final →
      Relation.ReflTransGen (M.Step w) c d → c = d := by
    intro c d hc hcd
    rcases hcd.cases_head with rfl | ⟨e, hce, -⟩
    · rfl
    · exact absurd hce (M.not_step_of_state_eq_final hc)
  rcases Relation.ReflTransGen.total_of_right_unique (hM.step_right_unique w) hi hi' with h | h
  · exact congrArg Config.output (key rfl h)
  · exact (congrArg Config.output (key rfl h)).symm

end TwoWayGSM

/-- **Deterministic two-way transduction (the family $\mathrm{2DGSM}$).** For alphabets
$\Sigma_1$ and $\Sigma_2$, a string transduction $m \subseteq \Sigma_1^* \times \Sigma_2^*$ is in
$\mathrm{2DGSM}$ if it is realized by a deterministic 2gsm with finitely many states.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 2
(the family $\mathrm{2DGSM}$ of transductions realized by deterministic 2gsm's), which defines it
for finite alphabets; here the alphabets are arbitrary types, and the states are required to be
finitely many. -/
def IsTwoWayDGSMTransduction (m : Set (List In × List Out)) : Prop :=
  ∃ (State : Type) (_ : Finite State) (M : TwoWayGSM State In Out),
    M.IsDeterministic ∧ M.transduction = m

/-- A string transduction `m` is in $\mathrm{2DGSM}$ exactly when, for some finite type of states
in `Type`, some deterministic 2gsm with these states realizes exactly `m`. -/
theorem isTwoWayDGSMTransduction_iff (m : Set (List In × List Out)) :
    IsTwoWayDGSMTransduction m ↔ ∃ (State : Type) (_ : Finite State)
      (M : TwoWayGSM State In Out), M.IsDeterministic ∧ M.transduction = m := by
  rw [IsTwoWayDGSMTransduction]

/-! ### A deterministic 2gsm realizing $w \mapsto ww$ -/

section Double

open TwoWayGSM

variable {In : Type*}

/- The machine `doubleGSM L`, for a list `L` of all letters, copies the input to the output from
left to right, walks back to the left end-marker and copies it again. Each state has one
instruction, which tests a single symbol, so the machine compares the symbol under its head with
the letters of `L` one after another, as Engelfriet and Hoogeboom (Section 2) test the alternatives
of a state in sequence. Its states: `inl 0` is initial, `inl 1` walks back to the left end-marker,
`inl 2` is final, and `inr (b, j)` scans the tape (on the second pass when `b` holds), testing the
symbol under the head against the letter `L[j]`. -/
private abbrev DoubleState (L : List In) := Fin 3 ⊕ (Bool × Fin (L.length + 1))

private def doubleInstr (L : List In) (s : DoubleState L) : Instruction (DoubleState L) In In :=
  match s with
  | .inl i =>
      if i = 1 then ⟨s, .leftEnd, .inr (true, 0), [], 1, s, [], -1⟩
      else ⟨s, .leftEnd, .inr (false, 0), [], 1, .inr (false, 0), [], 1⟩
  | .inr (b, j) =>
      if h : (j : ℕ) < L.length then
        ⟨s, .letter L[(j : ℕ)], .inr (b, 0), [L[(j : ℕ)]], 1, .inr (b, ⟨j + 1, by omega⟩), [], 0⟩
      else ⟨s, .rightEnd, if b then .inl 2 else .inl 1, [], if b then 0 else -1, s, [], 0⟩

private theorem doubleInstr_source (L : List In) (s : DoubleState L) :
    (doubleInstr L s).source = s := by
  unfold doubleInstr
  split <;> split_ifs <;> rfl

private theorem doubleInstr_inl_zero (L : List In) :
    doubleInstr L (.inl 0) =
      ⟨.inl 0, .leftEnd, .inr (false, 0), [], 1, .inr (false, 0), [], 1⟩ := by
  simp [doubleInstr]

private theorem doubleInstr_inl_one (L : List In) :
    doubleInstr L (.inl 1) = ⟨.inl 1, .leftEnd, .inr (true, 0), [], 1, .inl 1, [], -1⟩ := by
  simp [doubleInstr]

private theorem doubleInstr_inr_lt (L : List In) (b : Bool) (j : Fin (L.length + 1))
    (h : (j : ℕ) < L.length) :
    doubleInstr L (.inr (b, j)) = ⟨.inr (b, j), .letter L[(j : ℕ)], .inr (b, 0), [L[(j : ℕ)]], 1,
      .inr (b, ⟨j + 1, by omega⟩), [], 0⟩ := by
  simp [doubleInstr, h]

private theorem doubleInstr_inr_last (L : List In) (b : Bool) :
    doubleInstr L (.inr (b, Fin.last _)) = ⟨.inr (b, Fin.last _), .rightEnd,
      if b then .inl 2 else .inl 1, [], if b then 0 else -1, .inr (b, Fin.last _), [], 0⟩ := by
  simp [doubleInstr]

variable [DecidableEq In]

private def doubleGSM (L : List In) : TwoWayGSM (DoubleState L) In In where
  instructions := (Finset.univ.filter (· ≠ .inl 2)).image (doubleInstr L)
  initial := .inl 0
  final := .inl 2
  source_ne_final ι hι := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hι
    rw [doubleInstr_source]
    exact (Finset.mem_filter.mp hs).2

private theorem doubleInstr_mem {L : List In} {s : DoubleState L} (hs : s ≠ .inl 2) :
    doubleInstr L s ∈ (doubleGSM L).instructions :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

private theorem doubleGSM_isDeterministic (L : List In) : (doubleGSM L).IsDeterministic := by
  intro ι hι κ hκ h
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hι
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hκ
  rw [doubleInstr_source, doubleInstr_source] at h
  rw [h]

variable {L w : List In}

private theorem double_step_start :
    (doubleGSM L).Step w ⟨.inl 0, 0, []⟩ ⟨.inr (false, 0), 1, []⟩ := by
  refine ⟨doubleInstr L (.inl 0), doubleInstr_mem (by simp), doubleInstr_source _ _, .leftEnd,
    getElem?_tape_zero w, ?_, Nat.le_add_left 1 w.length⟩
  rw [doubleInstr_inl_zero]
  exact Or.inl ⟨rfl, rfl, by simp, rfl⟩

private theorem double_step_skip {b : Bool} {j : Fin (L.length + 1)} (h : (j : ℕ) < L.length)
    {i : ℕ} {z : List In} {t : HeadSymbol In} (ht : (tape w)[i]? = some t)
    (hne : t ≠ .letter L[(j : ℕ)]) (hi : i ≤ w.length + 1) :
    (doubleGSM L).Step w ⟨.inr (b, j), i, z⟩ ⟨.inr (b, ⟨j + 1, by omega⟩), i, z⟩ := by
  refine ⟨doubleInstr L (.inr (b, j)), doubleInstr_mem (by simp), doubleInstr_source _ _, t, ht,
    ?_, hi⟩
  rw [doubleInstr_inr_lt L b j h]
  exact Or.inr ⟨hne, rfl, by simp, by simp⟩

private theorem double_step_take {b : Bool} {j : Fin (L.length + 1)} (h : (j : ℕ) < L.length)
    {i : ℕ} {z : List In} (ht : (tape w)[i]? = some (.letter L[(j : ℕ)]))
    (hi : i + 1 ≤ w.length + 1) :
    (doubleGSM L).Step w ⟨.inr (b, j), i, z⟩ ⟨.inr (b, 0), i + 1, z ++ [L[(j : ℕ)]]⟩ := by
  refine ⟨doubleInstr L (.inr (b, j)), doubleInstr_mem (by simp), doubleInstr_source _ _, _, ht,
    ?_, hi⟩
  rw [doubleInstr_inr_lt L b j h]
  exact Or.inl ⟨rfl, rfl, by simp, rfl⟩

private theorem double_step_end_first {z : List In} :
    (doubleGSM L).Step w ⟨.inr (false, Fin.last _), w.length + 1, z⟩ ⟨.inl 1, w.length, z⟩ := by
  refine ⟨doubleInstr L (.inr (false, Fin.last _)), doubleInstr_mem (by simp),
    doubleInstr_source _ _, _, getElem?_tape_length_succ w, ?_, Nat.le_succ _⟩
  rw [doubleInstr_inr_last]
  exact Or.inl ⟨rfl, rfl, by simp, by simp⟩

private theorem double_step_end_second {z : List In} :
    (doubleGSM L).Step w ⟨.inr (true, Fin.last _), w.length + 1, z⟩ ⟨.inl 2, w.length + 1, z⟩ := by
  refine ⟨doubleInstr L (.inr (true, Fin.last _)), doubleInstr_mem (by simp),
    doubleInstr_source _ _, _, getElem?_tape_length_succ w, ?_, le_rfl⟩
  rw [doubleInstr_inr_last]
  exact Or.inl ⟨rfl, rfl, by simp, by simp⟩

private theorem double_step_back {i : ℕ} (hi : i < w.length) {z : List In} :
    (doubleGSM L).Step w ⟨.inl 1, i + 1, z⟩ ⟨.inl 1, i, z⟩ := by
  refine ⟨doubleInstr L (.inl 1), doubleInstr_mem (by simp), doubleInstr_source _ _, _,
    getElem?_tape_succ w hi, ?_, show i ≤ w.length + 1 by omega⟩
  rw [doubleInstr_inl_one]
  exact Or.inr ⟨by simp, rfl, by simp, by simp⟩

private theorem double_step_turn {z : List In} :
    (doubleGSM L).Step w ⟨.inl 1, 0, z⟩ ⟨.inr (true, 0), 1, z⟩ := by
  refine ⟨doubleInstr L (.inl 1), doubleInstr_mem (by simp), doubleInstr_source _ _, .leftEnd,
    getElem?_tape_zero w, ?_, Nat.le_add_left 1 w.length⟩
  rw [doubleInstr_inl_one]
  exact Or.inl ⟨rfl, rfl, by simp, by simp⟩

/- On the letter `w[i]`, scanning from the test of `L[j]`, where `w[i]` occurs in `L` at an index
at least `j`, ends one position to the right with `w[i]` written. -/
private theorem double_scan_letter {b : Bool} {i : ℕ} (hi : i < w.length) (z : List In) :
    ∀ (k : ℕ) (j : Fin (L.length + 1)), (j : ℕ) + k = L.length → w[i] ∈ L.drop j →
      Relation.ReflTransGen ((doubleGSM L).Step w) ⟨.inr (b, j), i + 1, z⟩
        ⟨.inr (b, 0), i + 2, z ++ [w[i]]⟩ := by
  intro k
  induction k with
  | zero =>
    intro j hj hmem
    rw [show (j : ℕ) = L.length by omega, List.drop_length] at hmem
    exact absurd hmem List.not_mem_nil
  | succ k ih =>
    intro j hj hmem
    have hjL : (j : ℕ) < L.length := by omega
    rw [List.drop_eq_getElem_cons hjL, List.mem_cons] at hmem
    by_cases heq : L[(j : ℕ)] = (w[i])
    · rw [← heq]
      exact .single (double_step_take hjL (by rw [getElem?_tape_succ w hi, heq]) (by omega))
    · refine .head (double_step_skip hjL (getElem?_tape_succ w hi) ?_ (by omega))
        (ih ⟨j + 1, by omega⟩ (by simp only; omega) (hmem.resolve_left (Ne.symm heq)))
      exact fun h => heq (HeadSymbol.letter.inj h).symm

/- At the right end-marker, scanning from the test of `L[j]` reaches the last test. -/
private theorem double_scan_end {b : Bool} (z : List In) :
    ∀ (k : ℕ) (j : Fin (L.length + 1)), (j : ℕ) + k = L.length →
      Relation.ReflTransGen ((doubleGSM L).Step w) ⟨.inr (b, j), w.length + 1, z⟩
        ⟨.inr (b, Fin.last _), w.length + 1, z⟩ := by
  intro k
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = Fin.last _ := Fin.ext (by simp only [Fin.val_last]; omega)
    exact .refl
  | succ k ih =>
    intro j hj
    have hjL : (j : ℕ) < L.length := by omega
    exact .head (double_step_skip hjL (getElem?_tape_length_succ w) (by simp) le_rfl)
      (ih ⟨j + 1, by omega⟩ (by simp only; omega))

/- A pass of the scan from position `i + 1` copies the rest of the input. -/
private theorem double_scan_pass (hL : ∀ a, a ∈ L) (b : Bool) :
    ∀ (k : ℕ) (z : List In) (i : ℕ), i + k = w.length →
      Relation.ReflTransGen ((doubleGSM L).Step w) ⟨.inr (b, 0), i + 1, z⟩
        ⟨.inr (b, 0), w.length + 1, z ++ w.drop i⟩ := by
  intro k
  induction k with
  | zero =>
    intro z i hi
    rw [show i = w.length by omega, List.drop_length, List.append_nil]
  | succ k ih =>
    intro z i hi
    have hiw : i < w.length := by omega
    have first := double_scan_letter (L := L) (b := b) hiw z L.length 0 (by simp)
      (by simpa using hL w[i])
    have rest := ih (z ++ [w[i]]) (i + 1) (by omega)
    rw [List.drop_eq_getElem_cons hiw]
    simpa using first.trans rest

/- Walking back from position `i` reaches the left end-marker. -/
private theorem double_back (z : List In) :
    ∀ i ≤ w.length, Relation.ReflTransGen ((doubleGSM L).Step w) ⟨.inl 1, i, z⟩ ⟨.inl 1, 0, z⟩ := by
  intro i
  induction i with
  | zero => intro _; exact .refl
  | succ i ih => intro hi; exact .head (double_step_back (by omega)) (ih (by omega))

private theorem double_translates (hL : ∀ a, a ∈ L) (w : List In) :
    (doubleGSM L).Translates w (w ++ w) := by
  refine ⟨w.length + 1, ?_⟩
  have p₁ := double_scan_pass (w := w) hL false w.length [] 0 (by omega)
  have p₂ := double_scan_pass (w := w) hL true w.length w 0 (by omega)
  have e₁ := double_scan_end (w := w) (L := L) (b := false) w L.length 0 (by simp)
  have e₂ := double_scan_end (w := w) (L := L) (b := true) (w ++ w) L.length 0 (by simp)
  simp only [zero_add, List.drop_zero, List.nil_append] at p₁ p₂
  exact .head double_step_start (p₁.trans (e₁.trans (.head double_step_end_first
    ((double_back w w.length le_rfl).trans (.head double_step_turn
      (p₂.trans (e₂.tail double_step_end_second)))))))

end Double

/-- **A deterministic 2gsm realizes $w \mapsto ww$.** For every finite alphabet $\Sigma$, the
string transduction $\{(w, ww) \mid w \in \Sigma^*\}$ is in $\mathrm{2DGSM}$: some deterministic
2gsm with finitely many states realizes it.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Introduction
(a 2gsm realizing $\{(w, ww) \mid w \in \{a, b\}^*\}$, stated there for the alphabet
$\{a, b\}$); derived here for every finite alphabet and with a deterministic machine. -/
theorem isTwoWayDGSMTransduction_append_self [Finite In] :
    IsTwoWayDGSMTransduction {p : List In × List In | p.2 = p.1 ++ p.1} := by
  classical
  obtain ⟨L, -, hL⟩ := Finite.exists_univ_list In
  refine ⟨_, inferInstance, doubleGSM L, doubleGSM_isDeterministic L, ?_⟩
  ext ⟨w, z⟩
  rw [TwoWayGSM.mem_transduction]
  refine ⟨fun h => (doubleGSM_isDeterministic L).functional h (double_translates hL w), ?_⟩
  rintro (rfl : z = w ++ w)
  exact double_translates hL w

end Cslib.Automata
