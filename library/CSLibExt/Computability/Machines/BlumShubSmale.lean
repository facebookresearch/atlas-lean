/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Blum-Shub-Smale machine execution

A finite Blum-Shub-Smale program acts on exact real registers, using a separate finite bank of
integer index registers. This is a register presentation of T. Gärtner and M. Ziegler,
*Real analytic machines and degrees: a topological view on algebraic limiting computation*,
Logical Methods in Computer Science 7(3), paper 11 (2011), §1.4, doi:10.2168/LMCS-7(3:11)2011.

The following conventions fix the details of this presentation. Real addresses and program
counters are numbered from zero. The real tape is unbounded: the input fills its initial segment
and the rest is zero. Index register zero starts at the input length; all other index registers
start at zero. Index instructions can copy, clear, increment, decrement and compare integer
values; there is no conversion from real values to addresses. A negative index is undefined
when used as a real address or output length. Division by zero and an instruction fetch outside
the program are undefined too. Such a configuration gets stuck rather than returning an output;
this is not an error branch that the program can catch. Only executing `halt` with a nonnegative
output length returns a finite prefix of the real tape.

`BSS.Machine.haltingDomain` is the set of inputs on which one fixed program halts. The universal
halting problem in Example 1.5(a) instead takes a code of a constant-free program together with
its input. Neither a universal interpreter nor oracle iteration is part of this model.
-/

@[expose] public section

namespace BSS

/-- Real registers can be named directly or by the current value of an index register.
The parameter `k` counts the index registers besides the distinguished register zero. -/
inductive Address (k : ℕ) where
  | direct (address : ℕ)
  | indirect (index : Fin (k + 1))

/-- The exact arithmetic operations available to a program. Division requires a nonzero divisor. -/
inductive Arithmetic where
  | add | sub | mul | div

/-- The two primitive branch tests, equality and strict inequality. -/
inductive Comparison where
  | eq | lt

/-- An instruction with `k + 1` index registers and `c` named real constants. Ordinary
instructions fall through to the next instruction; branches and jumps specify their targets. -/
inductive Instruction (k c : ℕ) where
  | load (dst : Address k) (constant : Fin c)
  | copy (dst src : Address k)
  | arith (op : Arithmetic) (dst lhs rhs : Address k)
  | branch (cmp : Comparison) (lhs rhs : Address k) (yes no : ℕ)
  | clearIndex (dst : Fin (k + 1))
  | copyIndex (dst src : Fin (k + 1))
  | incrementIndex (dst : Fin (k + 1))
  | decrementIndex (dst : Fin (k + 1))
  | branchIndex (cmp : Comparison) (lhs rhs : Fin (k + 1)) (yes no : ℕ)
  | jump (target : ℕ)
  | halt (length : Fin (k + 1))

/-- A finite program and its finite bank of real constants. With `c = 0`, there are no
loadable real constants, though the initial tape still has its usual zero padding. -/
structure Machine (k c : ℕ) where
  code : List (Instruction k c)
  constants : Fin c → ℝ

/-- The state consists of a program counter, an unbounded real tape and `k + 1` integer
index registers. Index registers are separate from the real tape. -/
structure Configuration (k : ℕ) where
  pc : ℕ
  tape : ℕ → ℝ
  index : Fin (k + 1) → ℤ

/-- Start at instruction zero with the input on the tape and its length in index register zero. -/
def Configuration.init {k : ℕ} (input : List ℝ) : Configuration k where
  pc := 0
  tape n := input[n]?.getD 0
  index i := if i = 0 then input.length else 0

/-- A step can continue in a new state, halt with an output, or get stuck without output.
In a fuel-bounded run, `running` also reports that the fuel has run out. -/
inductive Result (k : ℕ) where
  | running (state : Configuration k)
  | halted (output : List ℝ)
  | stuck

namespace Machine

variable {k c : ℕ}

/-- Execute one instruction. All operands are read in the old state, and every write changes
only its destination register. An undefined instruction returns `stuck`, never `halted`. -/
noncomputable def step (m : Machine k c) (s : Configuration k) : Result k := by
  classical
  let nonnegative? : ℤ → Option ℕ
    | .ofNat n => some n
    | .negSucc _ => none
  let resolve : Address k → Option ℕ
    | .direct n => some n
    | .indirect i => nonnegative? (s.index i)
  let eval (op : Arithmetic) (x y : ℝ) : Option ℝ :=
    match op with
    | .add => some (x + y)
    | .sub => some (x - y)
    | .mul => some (x * y)
    | .div => if y = 0 then none else some (x / y)
  let test {α : Type} [LT α] (cmp : Comparison) (x y : α) : Prop :=
    match cmp with
    | .eq => x = y
    | .lt => x < y
  let read (src : Address k) := (resolve src).map s.tape
  let write (dst : Address k) (x : ℝ) : Result k :=
    match resolve dst with
    | none => .stuck
    | some a => .running { s with pc := s.pc + 1, tape := fun i ↦ if i = a then x else s.tape i }
  let writeIndex (dst : Fin (k + 1)) (n : ℤ) : Result k :=
    .running { s with pc := s.pc + 1, index := fun i ↦ if i = dst then n else s.index i }
  exact match m.code[s.pc]? with
  | none => .stuck
  | some (.load dst constant) => write dst (m.constants constant)
  | some (.copy dst src) => (read src).elim .stuck (write dst)
  | some (.arith op dst lhs rhs) =>
    match read lhs, read rhs with
    | some x, some y => (eval op x y).elim .stuck (write dst)
    | _, _ => .stuck
  | some (.branch cmp lhs rhs yes no) =>
    match read lhs, read rhs with
    | some x, some y => .running { s with pc := if test cmp x y then yes else no }
    | _, _ => .stuck
  | some (.clearIndex dst) => writeIndex dst 0
  | some (.copyIndex dst src) => writeIndex dst (s.index src)
  | some (.incrementIndex dst) => writeIndex dst (s.index dst + 1)
  | some (.decrementIndex dst) => writeIndex dst (s.index dst - 1)
  | some (.branchIndex cmp lhs rhs yes no) =>
    .running { s with pc := if test cmp (s.index lhs) (s.index rhs) then yes else no }
  | some (.jump target) => .running { s with pc := target }
  | some (.halt length) =>
    match nonnegative? (s.index length) with
    | none => .stuck
    | some n => .halted ((List.range n).map s.tape)

/-- Execute at most `fuel` instructions, stopping at the first halt or undefined instruction.
The `halt` instruction itself takes one step. -/
noncomputable def runFrom (m : Machine k c) (s : Configuration k) (fuel : ℕ) : Result k :=
  match fuel with
  | 0 => .running s
  | n + 1 =>
    match m.step s with
    | .running next => m.runFrom next n
    | .halted output => .halted output
    | .stuck => .stuck

/-- A program computes the given output on an input if it halts with that output after finitely
many instructions from the initial configuration. -/
def Computes (m : Machine k c) (input output : List ℝ) : Prop :=
  ∃ fuel, m.runFrom (Configuration.init input) fuel = .halted output

/-- The halting domain of one program consists of the inputs on which it returns an output.
Neither a stuck computation nor one that runs forever belongs to the domain. -/
def haltingDomain (m : Machine k c) : Set (List ℝ) :=
  {input | ∃ output, m.Computes input output}

private lemma runFrom_halted_unique (m : Machine k c) {s : Configuration k} {a b : ℕ}
    {x y : List ℝ} (hx : m.runFrom s a = .halted x) (hy : m.runFrom s b = .halted y) : x = y := by
  induction a generalizing s b with
  | zero => simp [runFrom] at hx
  | succ a ih =>
    cases b with
    | zero => simp [runFrom] at hy
    | succ b =>
      cases h : m.step s with
      | running next => exact ih (by simpa [runFrom, h] using hx) (by simpa [runFrom, h] using hy)
      | halted output =>
        simp only [runFrom, h, Result.halted.injEq] at hx hy
        exact hx.symm.trans hy
      | stuck => simp [runFrom, h] at hx

/-- A deterministic BSS program has at most one output on each input, even when witnessed
by different fuel bounds. -/
lemma computes_unique {m : Machine k c} {input x y : List ℝ}
    (hx : m.Computes input x) (hy : m.Computes input y) : x = y := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact m.runFrom_halted_unique hx hy

end Machine

end BSS
