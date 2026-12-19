/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Unit-cost real RAM with exponentiation

A finite program acts on real-valued registers, with natural literals, indirect memory
access and branches. A dispatch costs one unit, including `exp` and `halt`. Division uses
Lean's total real division; indirect addresses must be nonnegative integers. These are
arithmetic costs, not bit complexity or the cost of approximating a real number.

Blum–Shub–Smale machines (`BSS.Machine` in `CSLibExt.Computability.Machines.BlumShubSmale`)
have no exponential, and they address the real tape only directly or through separate integer
index registers, never through a real value. This model has `exp` and reads addresses from
real words.
-/

@[expose] public section

namespace Cslib.Computability.RealExpRAM

/-- Instructions of a unit-cost arithmetic RAM. Operand fields are register addresses;
indirect reads and writes copy one word or reject a nonintegral or negative address. There
is no floor instruction returning a rounded real. Branch destinations are absolute
instruction indices: `branchLE a b yes no` continues at `yes` if word `a` is at most word `b`,
else at `no`. `literal` loads a natural number, never a real oracle or function. -/
inductive Instruction where
  | literal (dst k : ℕ)
  | read (dst addr : ℕ)
  | write (addr src : ℕ)
  | add (dst a b : ℕ)
  | sub (dst a b : ℕ)
  | mul (dst a b : ℕ)
  | div (dst a b : ℕ)
  | exp (dst a : ℕ)
  | branchLE (a b yes no : ℕ)
  | halt

/-- Execute at most `fuel` instructions. A missing instruction or an exhausted budget is
not a successful halt. The result includes the complete final memory, so intermediate
quantities as well as the answer can be required as outputs. -/
noncomputable def run (code : List Instruction) : ℕ → ℕ → (ℕ → ℝ) → Option (ℕ → ℝ)
  | 0, _, _ => none
  | fuel + 1, pc, mem =>
    let next := fun m => run code fuel (pc + 1) m
    match code[pc]? with
    | none => none
    | some .halt => some mem
    | some (.literal d k) => next (Function.update mem d k)
    | some (.read d a) => if mem a = (⌊mem a⌋₊ : ℕ) then
        next (Function.update mem d (mem ⌊mem a⌋₊)) else none
    | some (.write a b) => if mem a = (⌊mem a⌋₊ : ℕ) then
        next (Function.update mem ⌊mem a⌋₊ (mem b)) else none
    | some (.add d a b) => next (Function.update mem d (mem a + mem b))
    | some (.sub d a b) => next (Function.update mem d (mem a - mem b))
    | some (.mul d a b) => next (Function.update mem d (mem a * mem b))
    | some (.div d a b) => next (Function.update mem d (mem a / mem b))
    | some (.exp d a) => next (Function.update mem d (Real.exp (mem a)))
    | some (.branchLE a b yes no) => run code fuel (if mem a ≤ mem b then yes else no) mem

end Cslib.Computability.RealExpRAM
