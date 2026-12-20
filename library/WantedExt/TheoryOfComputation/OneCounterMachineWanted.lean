/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.CounterMachines
public import CSLibExt.Computability.Decidability.Reductions
public import Mathlib.Computability.Reduce

/-!
# Decidability and non-universality of deterministic one-counter machines

A deterministic one-counter machine is read as a counter-machine program
(`Cslib.Decidability.CounterInstr`) with at least one instruction whose increments and decrements
act on register `0`: its control states are the program counters `0, …, m - 1`, the counter is
register `0`, and it halts when its program counter leaves the program. Runs are
`Cslib.Decidability.counterExecN` from the state `{ counterInit [c] with pc := q }` (program
counter `q`, register `0` holding `c`, every other register holding `0`). Programs are numbered by
`programCode`, which writes each instruction as a tagged natural number (`instrCode`) and numbers
the list with Mathlib's encoding of `List ℕ`; `programOfCode` reads a number back. Decidability is
`Cslib.Decidability.CounterDecidable` on the numbers `Nat.pair (programCode M) (Nat.pair q c)`. A
program is Turing-universal when the halting problem `Cslib.Decidability.Halts` of partial
recursive codes many-one reduces (`ManyOneReducible`) to its halting on single inputs,
`(counterEval prog [x]).Dom`.

## Conventions

* INC is `inc 0`, JZDEC(q) is `jz 0 q` followed by `dec 0`, and HALT is a zero test, jumping past
  the end of the program, of a register that starts at `0` and that no instruction changes.
* A Turing-universal program is one with the many-one reduction above.
* A non-decreasing positive-counter cycle has net change `c_{t₂} - c_{t₁} ≥ 0`.

Related: `Cslib.Decidability.OneCounterAutomaton`,
`Cslib.Decidability.exists_not_tm2Decidable_dom_counterEval`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.OneCounterMachineWanted

open Decidability

/-- The number of a counter-machine instruction: `3 * r` for the increment of register `r`,
`3 * r + 1` for its decrement, and `3 * Nat.pair r q + 2` for the zero test of register `r` that
jumps to `q`. This numbering is introduced here. -/
private def instrCode : CounterInstr → ℕ
  | .inc r => 3 * r
  | .dec r => 3 * r + 1
  | .jz r q => 3 * Nat.pair r q + 2

/-- The counter-machine instruction with number `k`, inverse to `instrCode`: `3 * j` is the
increment of register `j`, `3 * j + 1` its decrement, and `3 * j + 2` the zero test of register
`(Nat.unpair j).1` that jumps to `(Nat.unpair j).2`. This numbering is introduced here. -/
private def instrOfCode (k : ℕ) : CounterInstr :=
  match k % 3 with
  | 0 => .inc (k / 3)
  | 1 => .dec (k / 3)
  | _ => .jz (k / 3).unpair.1 (k / 3).unpair.2

/-- The number of a counter-machine program: Mathlib's `Encodable` number of the list of the
numbers (`instrCode`) of its instructions. This numbering is introduced here. -/
private def programCode (prog : List CounterInstr) : ℕ :=
  Encodable.encode (prog.map instrCode)

/-- The counter-machine program with number `n`, inverse to `programCode`: the list of natural
numbers that Mathlib's `Encodable` decoding gives for `n` (empty if none), read instruction by
instruction with `instrOfCode`. This numbering is introduced here. -/
private def programOfCode (n : ℕ) : List CounterInstr :=
  ((Encodable.decode (α := List ℕ) n).getD []).map instrOfCode

private theorem instrOfCode_instrCode (instr : CounterInstr) :
    instrOfCode (instrCode instr) = instr := by
  cases instr with
  | inc r =>
    have h : 3 * r % 3 = 0 := by omega
    simp only [instrCode, instrOfCode, h]
    congr 1
    omega
  | dec r =>
    have h : (3 * r + 1) % 3 = 1 := by omega
    simp only [instrCode, instrOfCode, h]
    congr 1
    omega
  | jz r q =>
    have h : (3 * Nat.pair r q + 2) % 3 = 2 := by omega
    have h' : (3 * Nat.pair r q + 2) / 3 = Nat.pair r q := by omega
    simp only [instrCode, instrOfCode, h, h', Nat.unpair_pair]

private theorem programOfCode_programCode (prog : List CounterInstr) :
    programOfCode (programCode prog) = prog := by
  simp [programOfCode, programCode, Function.comp_def, instrOfCode_instrCode]

/-- **Decidability and non-universality of deterministic one-counter machines.** A deterministic
one-counter machine is a counter-machine program $M$ with $m \ge 1$ instructions whose increments
and decrements act on register $0$, the counter; its zero tests may name any register, and a zero
test of a register other than $0$, which starts at $0$ and which no instruction changes, is an
unconditional jump. For a state $q$ and a counter value $c$, run $M$ from program counter $q$ with
the counter holding $c$ and every other register holding $0$, and let $q_t$ and $c_t$ be the
program counter and the counter after $t$ steps; $M$ halts from $(q, c)$ when $q_t \ge m$ for some
$t$. Number programs by writing the increment of register $r$ as $3r$, its decrement as $3r + 1$
and the zero test of register $r$ that jumps to $q$ as $3\,\mathrm{pair}(r, q) + 2$, and numbering
the resulting list of natural numbers with Mathlib's encoding of lists, where $\mathrm{pair}$ is
Mathlib's pairing of natural numbers (`Nat.pair`); let $\ulcorner M \urcorner$ be the number of
$M$. Then:

1. Halting is decidable by a counter machine, uniformly in the machine: some counter-machine
   program, on the input $\mathrm{pair}(\ulcorner M \urcorner, \mathrm{pair}(q, c))$, outputs $1$
   if $M$ is a deterministic one-counter machine that halts from $(q, c)$ and $0$ otherwise.
2. For every such $M$ and all $q$ and $c$, the run halts, or it repeats a zero-counter state:
   $q_{t_1} = q_{t_2} < m$ and $c_{t_1} = c_{t_2} = 0$ for some $t_1 < t_2$; or it enters a
   non-decreasing positive-counter cycle: $q_{t_1} = q_{t_2} < m$, $c_{t_1} \le c_{t_2}$ and
   $c_t > 0$ for every $t$ with $t_1 \le t \le t_2$, for some $t_1 < t_2$.
3. No such $M$ is Turing-universal.
4. Some counter-machine program whose increments and decrements act on registers $0$ and $1$
   only is Turing-universal.

A program is Turing-universal when some computable map sends every pair $(e, n)$ of a partial
recursive code $e$ and a natural number $n$ to an input $x$ such that the program, started at
program counter $0$ with $x$ in register $0$ and every other register holding $0$, halts exactly
when $e$ halts on $n$. By 3 and 4, two counters is the exact minimum for universality.

The instructions INC, JZDEC($q$) (if the counter is $0$, jump to $q$; otherwise decrement it) and
HALT of a one-counter machine are the increment of register $0$, a zero test of register $0$ that
jumps to $q$ followed by the decrement of register $0$, and a zero test of a register other than
$0$ that jumps past the end of the program. A non-decreasing positive-counter cycle has net change
$c_{t_2} - c_{t_1} \ge 0$. The numbering of programs by lists of tagged natural numbers is
introduced here.

Source: [M. L. Minsky, *Computation: Finite and Infinite Machines* (Chapter 14, Section
14.1)][minsky1967computation] (not read; unverified); [L. G. Valiant and M. S. Paterson,
*Deterministic one-counter automata* (Section 2)][valiant1975deterministic] (not read;
unverified). -/
theorem_wanted oneCounterMachine_halting_decidable_not_universal :
    (CounterDecidable fun n ↦
        let prog := programOfCode n.unpair.1
        prog ≠ [] ∧
          (∀ instr ∈ prog, match instr with | .inc r | .dec r => r = 0 | .jz _ _ => True) ∧
          ∃ t, prog.length ≤ (counterExecN prog t
            { counterInit [n.unpair.2.unpair.2] with pc := n.unpair.2.unpair.1 }).pc) ∧
      (∀ (prog : List CounterInstr) (q c : ℕ), prog ≠ [] →
        (∀ instr ∈ prog, match instr with | .inc r | .dec r => r = 0 | .jz _ _ => True) →
        let s : ℕ → CounterState := fun t ↦ counterExecN prog t { counterInit [c] with pc := q }
        (∃ t, prog.length ≤ (s t).pc) ∨
          (∃ t₁ t₂, t₁ < t₂ ∧ (s t₂).pc < prog.length ∧ (s t₁).pc = (s t₂).pc ∧
            (s t₁).regs 0 = 0 ∧ (s t₂).regs 0 = 0) ∨
          ∃ t₁ t₂, t₁ < t₂ ∧ (s t₂).pc < prog.length ∧ (s t₁).pc = (s t₂).pc ∧
            (s t₁).regs 0 ≤ (s t₂).regs 0 ∧ ∀ t, t₁ ≤ t → t ≤ t₂ → 0 < (s t).regs 0) ∧
      (∀ prog : List CounterInstr, prog ≠ [] →
        (∀ instr ∈ prog, match instr with | .inc r | .dec r => r = 0 | .jz _ _ => True) →
        ¬ManyOneReducible Halts fun x : ℕ ↦ (counterEval prog [x]).Dom) ∧
      ∃ prog : List CounterInstr,
        (∀ instr ∈ prog, match instr with | .inc r | .dec r => r < 2 | .jz _ _ => True) ∧
        ManyOneReducible Halts fun x : ℕ ↦ (counterEval prog [x]).Dom

end Cslib.OneCounterMachineWanted
