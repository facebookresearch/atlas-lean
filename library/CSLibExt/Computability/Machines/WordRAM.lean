/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Basic

/-!
# The word-RAM model

Finite programs with indirect access to a bounded array of fixed-width words, unit-cost
instructions and exact running time. The fine-grained model uses logarithmic word widths.
-/

public section

namespace Cslib.Computability.Machines.WordRAM

/-- **Word-RAM operations.** The operation codes are addition, subtraction, multiplication,
integer division, remainder, bitwise AND, OR, XOR and complement, logical left and right shifts,
and comparisons for equality, strict order and non-strict order. -/
inductive Op : Type where
  | add | sub | mul | div | mod
  | and | or | xor | not | shl | shr
  | eq | lt | le

/-- **Evaluation of word-RAM operations.** For a natural width $w$, the two arguments are
unsigned $w$-bit words and the result is reduced modulo $2^w$. Division rounds down; division
by zero gives zero and remainder by zero gives the dividend. Complement ignores the second
argument. Shifts use the second argument as the distance, filling with zeros, and comparisons
return one for true and zero for false before reduction. At width zero the only word is zero. -/
def Op.eval {w : Nat} (op : Op) (a b : BitVec w) : BitVec w :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => BitVec.ofNat w (a.toNat / b.toNat)
  | .mod => BitVec.ofNat w (a.toNat % b.toNat)
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .not => ~~~a
  | .shl => if b.toNat < w then a <<< b.toNat else 0
  | .shr => a >>> b.toNat
  | .eq => if a = b then 1 else 0
  | .lt => if a.toNat < b.toNat then 1 else 0
  | .le => if a.toNat ≤ b.toNat then 1 else 0

namespace Op

variable {w : Nat} (a b : BitVec w)

@[simp] lemma eval_add : add.eval a b = a + b := by rfl
@[simp] lemma eval_sub : sub.eval a b = a - b := by rfl
@[simp] lemma eval_mul : mul.eval a b = a * b := by rfl
@[simp] lemma eval_div : div.eval a b = BitVec.ofNat w (a.toNat / b.toNat) := by rfl
@[simp] lemma eval_mod : mod.eval a b = BitVec.ofNat w (a.toNat % b.toNat) := by rfl
@[simp] lemma eval_and : and.eval a b = a &&& b := by rfl
@[simp] lemma eval_or : or.eval a b = a ||| b := by rfl
@[simp] lemma eval_xor : xor.eval a b = a ^^^ b := by rfl
@[simp] lemma eval_not : not.eval a b = ~~~a := by rfl
@[simp] lemma eval_shl : shl.eval a b = if b.toNat < w then a <<< b.toNat else 0 := by rfl
@[simp] lemma eval_shr : shr.eval a b = a >>> b.toNat := by rfl
@[simp] lemma eval_eq : eq.eval a b = if a = b then 1 else 0 := by rfl
@[simp] lemma eval_lt : lt.eval a b = if a.toNat < b.toNat then 1 else 0 := by rfl
@[simp] lemma eval_le : le.eval a b = if a.toNat ≤ b.toNat then 1 else 0 := by rfl

end Op

/-- **Word-RAM instructions.** An instruction writes a natural literal to a register, applies
a word operation to two registers and writes the result to a register, loads a cell into a
register or stores a register in a cell, or branches to one of two fixed positions on a
register's zero test. A load or store takes its address from a register, which may be the
data register itself. Register names and program positions are natural numbers. -/
inductive Instruction where
  | literal (dst value : Nat)
  | compute (dst : Nat) (op : Op) (a b : Nat)
  | load (dst address : Nat)
  | store (address src : Nat)
  | branch (condition zeroTarget nonzeroTarget : Nat)

/-- **Word-RAM state.** For natural numbers $w$ and $S$, a state has a natural program counter,
registers named by natural numbers and an array of $S$ cells indexed from zero. Registers and
cells hold $w$-bit words. Only statically named registers are accessible to a program. -/
structure State (w S : Nat) where
  pc : Nat
  reg : Nat → BitVec w
  mem : Fin S → BitVec w

/-- **One word-RAM instruction.** For a state with $S$ cells of width $w$, a successful
instruction returns the new state. A literal writes its value modulo $2^w$ to the destination
register. A computation applies its word operation to both source register values from the
old state and writes the result to the destination register. A load copies a cell to a
register and a store copies a register to a cell. Both use the old unsigned address register
value, even when the data register is the same. An address at least $S$ gives no result;
this is the only failure. A branch sets the counter to its first target if the tested register
is zero and to its second target otherwise. Every other successful instruction advances the
counter by one. Registers and cells other than the destination are unchanged. -/
def step {w S : Nat} (i : Instruction) (s : State w S) : Option (State w S) :=
  let write := fun dst value =>
    some { s with pc := s.pc + 1, reg := Function.update s.reg dst value }
  match i with
  | .literal dst value => write dst (BitVec.ofNat w value)
  | .compute dst op a b => write dst (op.eval (s.reg a) (s.reg b))
  | .load dst address =>
    let a := (s.reg address).toNat
    if h : a < S then write dst (s.mem ⟨a, h⟩) else none
  | .store address src =>
    let a := (s.reg address).toNat
    if h : a < S then
      some { s with pc := s.pc + 1, mem := Function.update s.mem ⟨a, h⟩ (s.reg src) }
    else none
  | .branch condition z nz => some { s with pc := if s.reg condition = 0 then z else nz }

section

variable {w S : Nat} (s : State w S)

lemma step_literal (dst value : Nat) :
    step (.literal dst value) s = some { s with
      pc := s.pc + 1
      reg := Function.update s.reg dst (BitVec.ofNat w value) } := by rfl

lemma step_compute (dst : Nat) (op : Op) (a b : Nat) :
    step (.compute dst op a b) s = some { s with
      pc := s.pc + 1
      reg := Function.update s.reg dst (op.eval (s.reg a) (s.reg b)) } := by rfl

lemma step_load (dst address : Nat) :
    step (.load dst address) s =
      if h : (s.reg address).toNat < S then
        some { s with
          pc := s.pc + 1
          reg := Function.update s.reg dst (s.mem ⟨(s.reg address).toNat, h⟩) }
      else none := by rfl

lemma step_store (address src : Nat) :
    step (.store address src) s =
      if h : (s.reg address).toNat < S then
        some { s with
          pc := s.pc + 1
          mem := Function.update s.mem ⟨(s.reg address).toNat, h⟩ (s.reg src) }
      else none := by rfl

lemma step_branch (condition z nz : Nat) :
    step (.branch condition z nz) s =
      some { s with pc := if s.reg condition = 0 then z else nz } := by rfl

end

/-- **Exact execution of a word-RAM program.** For a finite list of instructions and an
initial state of any width and memory size, return the final state if the counter first leaves
the zero-based list after exactly $t$ successful instructions, and no result otherwise.
An initially out-of-range counter takes zero steps. A failed memory access is not a halt. -/
def runExact {w S : Nat} (program : List Instruction) : Nat → State w S → Option (State w S)
  | 0, s => if program.length ≤ s.pc then some s else none
  | t + 1, s => do
    let i ← program[s.pc]?
    let next ← step i s
    runExact program t next

lemma runExact_zero {w S : Nat} (program : List Instruction) (s : State w S) :
    runExact program 0 s = if program.length ≤ s.pc then some s else none := by rfl

lemma runExact_succ {w S : Nat} (program : List Instruction) (t : Nat) (s : State w S) :
    runExact program (t + 1) s =
      program[s.pc]?.bind fun i => (step i s).bind (runExact program t) := by rfl

/-- **The word-RAM model.** A finite program runs in exactly $t$ unit-cost instructions on
$n$ input words with final state $s$ if and only if the following conditions hold. For every
natural size $m$, the cell count $S(m)$ and bit width $w(m)$ satisfy $m ≤ S(m) ≤ 2^{w(m)}$.
The logarithmic upper bound on $w$ is a separate condition, `FineGrainedWidth`.

At size $n$, the input occupies the first $n$ cells. The remaining cells, registers and
program counter start at zero. Empty inputs are allowed. Words are unsigned. Literals and
arithmetic results wrap modulo $2^{w(n)}$; division by zero returns zero and remainder by
zero returns the dividend. Shifts fill with zeros. Comparisons return one for true and
zero for false, reduced to the word width. At width zero the only word is zero.

Each instruction costs one step. A memory access outside the array fails rather than halting.
The counter first leaves the zero-based instruction list after exactly $t$ successful steps,
with counter, registers and memory as in $s$. The empty program takes zero steps. -/
def RunsIn (program : List Instruction) (w S : Nat → Nat) {n : Nat} (input : Fin n → BitVec (w n))
    (t : Nat) (s : State (w n) (S n)) : Prop :=
  (∀ m, m ≤ S m ∧ S m ≤ 2 ^ w m) ∧
  runExact program t {
    pc := 0
    reg := fun _ => 0
    mem := fun a => if h : a.val < n then input ⟨a.val, h⟩ else 0 } = some s

lemma runsIn_iff (program : List Instruction) (w S : Nat → Nat) {n : Nat}
    (input : Fin n → BitVec (w n)) (t : Nat) (s : State (w n) (S n)) :
    RunsIn program w S input t s ↔
      (∀ m, m ≤ S m ∧ S m ≤ 2 ^ w m) ∧
      runExact program t {
        pc := 0
        reg := fun _ => 0
        mem := fun a => if h : a.val < n then input ⟨a.val, h⟩ else 0 } = some s := Iff.rfl

/-- **Fine-grained word-RAM width.** A word width $w$ assigning a natural number of bits to
each natural input size is logarithmically bounded if there are natural numbers $C,N$ such
that $w(n) \le C\lfloor\log_2 n\rfloor$ for every $n \ge N$. The integer logarithm of zero
is taken to be zero. This is an additional restriction on the width, not a memory bound. -/
def FineGrainedWidth (w : Nat → Nat) : Prop :=
  ∃ C N : Nat, ∀ n ≥ N, w n ≤ C * Nat.log2 n

lemma fineGrainedWidth_iff (w : Nat → Nat) :
    FineGrainedWidth w ↔ ∃ C N : Nat, ∀ n ≥ N, w n ≤ C * Nat.log2 n := Iff.rfl

end Cslib.Computability.Machines.WordRAM
