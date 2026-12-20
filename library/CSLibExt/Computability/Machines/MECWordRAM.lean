/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMEC

/-!
# A word RAM for the coverage-parameterized MEC program

A random-access machine with registers and memory of natural-number words reduced modulo a word
range at every write, read-only random access to sorted coverage lists of a fragment matrix, and
an output convention for a grouping and two haplotypes.
-/

@[expose] public section

namespace Cslib.Computability.Machines.MECWordRAM

open Cslib.Bioinformatics.Haplotyping.CoverageMEC

/-- **Input fields of the coverage-parameterized MEC word RAM.** The read-only input fields of the
RAM: the number of rows, the number of sites, the number of rows covering a site (`depth`), and the
row and its allele at a given slot of a site's coverage list (`row`, `allele`). -/
inductive InputField
  | rowCount | siteCount | depth | row | allele

def inputValue {m n : ℕ} (M : FragmentMatrix m n) (rows : Fin n → List (Fin m))
    (field : InputField) (j k : ℕ) : ℕ :=
  match field with
  | .rowCount => m
  | .siteCount => n
  | .depth => if hj : j < n then (rows ⟨j, hj⟩).length else 0
  | .row => if hj : j < n then
      ((rows ⟨j, hj⟩)[k]?).map Fin.val |>.getD 0
    else 0
  | .allele => if hj : j < n then
      match (rows ⟨j, hj⟩)[k]? with
      | none => 0
      | some r => match M r ⟨j, hj⟩ with
        | none => 0
        | some false => 1
        | some true => 2
    else 0

/-- **Arithmetic operations of the coverage-parameterized MEC word RAM.** The RAM's arithmetic
operations on natural numbers: addition, truncated subtraction, multiplication, division, remainder,
and the comparison `a ≤ b` with value `1` or `0`. -/
inductive Arithmetic
  | add | sub | mul | div | mod | lessEqual

def Arithmetic.eval (op : Arithmetic) (a b : ℕ) : ℕ :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b
  | .mod => a % b
  | .lessEqual => if a ≤ b then 1 else 0

/-- **Instructions of the coverage-parameterized MEC word RAM.** A RAM instruction: write a literal
to a register; apply an arithmetic operation to two registers; load from, or store to, the memory
address held in a register; read an input field at the site and slot held in two registers; jump to
one of two targets according to whether a register is zero; or halt. -/
inductive Instruction
  | literal (dst value : ℕ)
  | arithmetic (dst : ℕ) (op : Arithmetic) (a b : ℕ)
  | load (dst address : ℕ)
  | store (address src : ℕ)
  | input (dst : ℕ) (field : InputField) (j k : ℕ)
  | branch (condition zeroTarget nonzeroTarget : ℕ)
  | halt

structure Configuration where
  pc : ℕ
  registers : ℕ → ℕ
  memory : ℕ → ℕ
  halted : Bool

/-- **Word width of the coverage-parameterized MEC program.** The word width `t + ⌊log₂ (m + 1)⌋ +
⌊log₂ (n + 1)⌋ + C` for `m` rows, `n` sites, coverage `t` and a constant `C`. -/
def wordBits (m n t C : ℕ) : ℕ := t + Nat.log2 (m + 1) + Nat.log2 (n + 1) + C

def initial : Configuration := ⟨0, fun _ => 0, fun _ => 0, false⟩

def writeWord (mem : ℕ → ℕ) (address value : ℕ) : ℕ → ℕ :=
  fun a => if a = address then value else mem a

/-- **One step of the word RAM of the coverage-parameterized MEC statement.** One RAM step: a halted
configuration is unchanged, and a missing instruction or `halt` halts. Otherwise the instruction at
the program counter is executed, every value written to a register or to memory is reduced modulo
`wordRange`, and the program counter advances by one, or is set to the chosen target by a jump. -/
def step (wordRange : ℕ) (program : List Instruction) (readInput : InputField → ℕ → ℕ → ℕ)
    (s : Configuration) : Configuration :=
  if s.halted then s else
  match program[s.pc]? with
  | none => { s with halted := true }
  | some .halt => { s with halted := true }
  | some (.literal dst value) =>
      { s with pc := s.pc + 1, registers := writeWord s.registers dst (value % wordRange) }
  | some (.arithmetic dst op a b) =>
      { s with
        pc := s.pc + 1
        registers := writeWord s.registers dst
          (op.eval (s.registers a) (s.registers b) % wordRange) }
  | some (.load dst address) =>
      { s with
        pc := s.pc + 1
        registers := writeWord s.registers dst (s.memory (s.registers address) % wordRange) }
  | some (.store address src) =>
      { s with
        pc := s.pc + 1
        memory := writeWord s.memory (s.registers address) (s.registers src % wordRange) }
  | some (.input dst field j k) =>
      { s with
        pc := s.pc + 1
        registers := writeWord s.registers dst
          (readInput field (s.registers j) (s.registers k) % wordRange) }
  | some (.branch condition zeroTarget nonzeroTarget) =>
      { s with pc := if s.registers condition = 0 then zeroTarget else nonzeroTarget }

def run (wordRange : ℕ) (program : List Instruction) (readInput : InputField → ℕ → ℕ → ℕ)
    (steps : ℕ) : Configuration :=
  (step wordRange program readInput)^[steps] initial

/-- **Output group of a row.** The output group of row `r`: `true` exactly when the memory word at
address `1 + r` is nonzero. -/
def outputGroup (m : ℕ) (s : Configuration) : Fin m → Bool :=
  fun r => s.memory (1 + r.val) != 0

def outputHaplotype (m n : ℕ) (group : Bool) (s : Configuration) : Fin n → Bool :=
  fun j => s.memory (1 + m + (if group then n else 0) + j.val) != 0

end Cslib.Computability.Machines.MECWordRAM
