/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fin.Basic

/-!
# Binary register programs

A small structured programming language over finitely many registers holding natural numbers,
with a step-counting big-step semantics. Its primitive statements are the ones a multi-stack
Turing machine performs in time linear in the bit length of its operands: clearing, incrementing,
copying, adding, truncated subtraction, doubling and halving. Each primitive statement, each
evaluated branch condition and each loop test costs one step.

No primitive statement lengthens the binary representation of any register by more than one bit,
so after `t` steps every register has at most `s + t` bits, where `s` bounds the bit length of
the initial registers. A run of `t` steps is therefore simulated by a multi-stack Turing machine
in time polynomial in `s + t`, which makes the language a sound costed program model for the
class `P`.

## Main definitions

* `Cslib.Complexity.BinReg.Stmt`: programs over `R` registers.
* `Cslib.Complexity.BinReg.Exec`: `Exec p σ σ' t` says that `p`, started with registers `σ`,
  terminates with registers `σ'` after exactly `t` steps.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

/- **Register files.** The contents of `R` registers, each a natural number. -/
abbrev Regs (R : ℕ) := Fin R → ℕ

/- **Branch conditions.** `lt i j` tests $r_i < r_j$ and `odd i` tests whether $r_i$ is odd. -/
inductive Cond (R : ℕ) where
  | lt (i j : Fin R)
  | odd (i : Fin R)
  deriving DecidableEq

/- **Evaluation of a branch condition** on a register file. -/
def Cond.eval {R : ℕ} : Cond R → Regs R → Bool
  | .lt i j, σ => decide (σ i < σ j)
  | .odd i, σ => σ i % 2 == 1

/-- **Binary register programs.** A binary register program over registers $r_0, \dots, r_{R-1}$,
each holding a natural number, is built from the primitive statements $r_i := 0$, $r_i := r_i + 1$,
$r_i := r_j$, $r_i := r_j + r_k$, $r_i := r_j \mathbin{\dot-} r_k$ (subtraction truncated at $0$),
$r_i := 2 r_i$ and $r_i := \lfloor r_i / 2 \rfloor$, whose operands are read before the target is
written, by sequencing, by branching on a condition $r_j < r_k$ or "$r_j$ is odd", and by while
loops on such a condition.

Source: derived here. -/
inductive Stmt (R : ℕ) where
  | zero (i : Fin R)
  | inc (i : Fin R)
  | copy (i j : Fin R)
  | add (i j k : Fin R)
  | sub (i j k : Fin R)
  | dbl (i : Fin R)
  | half (i : Fin R)
  | seq (s u : Stmt R)
  | ite (c : Cond R) (s u : Stmt R)
  | loop (c : Cond R) (body : Stmt R)
  deriving DecidableEq

/-- **Running a binary register program.** A binary register program, started with given register
contents, terminates with final register contents after exactly $t$ steps, where a primitive
statement takes one step, a branch takes one step to evaluate its condition plus the steps of the
branch taken, and a while loop takes one step for each evaluation of its condition plus the steps
of its iterations.

Source: derived here. -/
inductive Exec {R : ℕ} : Stmt R → Regs R → Regs R → ℕ → Prop
  | zero (i : Fin R) (σ : Regs R) : Exec (.zero i) σ (Function.update σ i 0) 1
  | inc (i : Fin R) (σ : Regs R) : Exec (.inc i) σ (Function.update σ i (σ i + 1)) 1
  | copy (i j : Fin R) (σ : Regs R) : Exec (.copy i j) σ (Function.update σ i (σ j)) 1
  | add (i j k : Fin R) (σ : Regs R) : Exec (.add i j k) σ (Function.update σ i (σ j + σ k)) 1
  | sub (i j k : Fin R) (σ : Regs R) : Exec (.sub i j k) σ (Function.update σ i (σ j - σ k)) 1
  | dbl (i : Fin R) (σ : Regs R) : Exec (.dbl i) σ (Function.update σ i (2 * σ i)) 1
  | half (i : Fin R) (σ : Regs R) : Exec (.half i) σ (Function.update σ i (σ i / 2)) 1
  | seq {s u : Stmt R} {σ σ₁ σ₂ : Regs R} {t₁ t₂ : ℕ} :
      Exec s σ σ₁ t₁ → Exec u σ₁ σ₂ t₂ → Exec (.seq s u) σ σ₂ (t₁ + t₂)
  | iteTrue {c : Cond R} {s u : Stmt R} {σ σ' : Regs R} {t : ℕ} :
      c.eval σ = true → Exec s σ σ' t → Exec (.ite c s u) σ σ' (t + 1)
  | iteFalse {c : Cond R} {s u : Stmt R} {σ σ' : Regs R} {t : ℕ} :
      c.eval σ = false → Exec u σ σ' t → Exec (.ite c s u) σ σ' (t + 1)
  | loopFalse {c : Cond R} {body : Stmt R} {σ : Regs R} :
      c.eval σ = false → Exec (.loop c body) σ σ 1
  | loopTrue {c : Cond R} {body : Stmt R} {σ σ₁ σ₂ : Regs R} {t₁ t₂ : ℕ} :
      c.eval σ = true → Exec body σ σ₁ t₁ → Exec (.loop c body) σ₁ σ₂ t₂ →
        Exec (.loop c body) σ σ₂ (t₁ + t₂ + 1)

/- **Initial register file.** Register `i` holds `n` and every other register holds `0`. -/
def initRegs {R : ℕ} (i : Fin R) (n : ℕ) : Regs R := Function.update (fun _ => 0) i n

end Cslib.Complexity.BinReg
