/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Function.Basic

/-!
# GOTO programs on natural number registers

A program has `m` instructions and one final location, and uses `n + 1` registers.
For `j : Fin m`, the instruction at `j.castSucc` falls through to `j.succ` unless it takes
an equality jump. The target may be any location, including the final one.

## References

- [B. Finkbeiner, P. Heim and N. Passing, *Temporal Stream Logic modulo Theories*
  (Appendix C, Definition 5, p. 30, and input initialization, p. 32)][finkbeiner2022tsl]
  (not read; unverified).
-/

@[expose] public section

namespace Cslib

/-- An instruction with register indices `0` through `n` and jump targets `0` through `m`. -/
inductive GotoProgram.Instr (m n : ℕ) where
  /-- Add one to `r` and advance. -/
  | inc (r : Fin (n + 1))
  /-- Clear `r` and advance. -/
  | reset (r : Fin (n + 1))
  /-- Jump to `target` if `r` and `t` contain equal values, and advance otherwise. -/
  | jumpEq (r t : Fin (n + 1)) (target : Fin (m + 1))

/-- A GOTO program with locations `0` through `m` and natural number registers `0` through `n`.
Each location except `m` has one instruction; location `m` halts.

Source: [B. Finkbeiner, P. Heim and N. Passing, *Temporal Stream Logic modulo Theories*
(Appendix C, Definition 5, p. 30)][finkbeiner2022tsl] (not read; unverified). -/
structure GotoProgram (m n : ℕ) where
  /-- Instruction at each nonterminal location. -/
  code : Fin m → GotoProgram.Instr m n

namespace GotoProgram

/-- A location and the current contents of all registers. -/
structure State (m n : ℕ) where
  /-- The next location to execute, or `Fin.last m` at a halt. -/
  pc : Fin (m + 1)
  /-- The natural number in each register. -/
  regs : Fin (n + 1) → ℕ

variable {m n : ℕ}

/-- Execution starts at location zero with input `a` in register zero and zeros elsewhere.

Source: [B. Finkbeiner, P. Heim and N. Passing, *Temporal Stream Logic modulo Theories*
(Appendix C, p. 32)][finkbeiner2022tsl] (not read; unverified). -/
def State.initial (a : ℕ) : State m n :=
  ⟨0, Fin.cons a (fun _ => 0)⟩

/-- Execute an instruction at location `j.castSucc`. Increment and reset change only `r` and
advance to `j.succ`. A jump preserves all registers and selects its target on equality,
`j.succ` otherwise. -/
def Instr.exec (instr : Instr m n) (j : Fin m) (v : Fin (n + 1) → ℕ) : State m n :=
  match instr with
  | .inc r => ⟨j.succ, Function.update v r (v r + 1)⟩
  | .reset r => ⟨j.succ, Function.update v r 0⟩
  | .jumpEq r t target => ⟨if v r = v t then target else j.succ, v⟩

/-- Execute the current instruction, returning `none` at the final location. -/
def step (p : GotoProgram m n) (s : State m n) : Option (State m n) :=
  Fin.snoc (α := fun _ => Option (State m n))
    (fun j => some ((p.code j).exec j s.regs)) none s.pc

/-- At any nonterminal location the program executes its instruction. -/
@[simp]
theorem step_castSucc (p : GotoProgram m n) (j : Fin m) (v : Fin (n + 1) → ℕ) :
    p.step ⟨j.castSucc, v⟩ = some ((p.code j).exec j v) := by
  simp [step]

/-- The final location is exactly the one with no transition. -/
@[simp]
theorem step_eq_none_iff (p : GotoProgram m n) (s : State m n) :
    p.step s = none ↔ s.pc = Fin.last m := by
  obtain ⟨pc, v⟩ := s
  cases pc using Fin.lastCases <;> simp [step, Fin.castSucc_ne_last]

end GotoProgram

end Cslib
