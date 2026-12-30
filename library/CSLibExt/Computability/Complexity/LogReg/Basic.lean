/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic

/-!
# Log-space register programs

A small structured programming language over finitely many registers holding natural numbers,
with read-only access to a Boolean input word `x`, and a big-step semantics that bounds every
register along the run. A program whose registers stay below `2 ^ (c * ⌊log₂ (|x| + 1)⌋ + c)` on
every input decides its language in logarithmic space
(`Cslib.Complexity.LogReg.mem_LogSpace_of_exec`, in `LogReg.LogSpace`).

## Design

* **Registers and bounds.** A run is `Exec x B p σ σ'`: on input `x`, the program `p`, started
  with registers `σ`, terminates with registers `σ'`, and every register file the run reaches,
  including the ones at which branch and loop conditions are evaluated, has all its values below
  `B`. The semantics counts no steps: logarithmic space allows any running time, and the compiler
  only needs the run to terminate.
* **Primitives.** The primitive statements (`Prim`) clear, increment and decrement a register,
  copy, add and subtract (truncated) registers, double and halve a register, read the input
  symbol at the position held in a register (coded `0` for `false`, `1` for `true` and `2` past the
  end of the input) and read the length of the input. Branches and while loops test `<` and `=`
  between registers, parity, and negations of these (`Cond`).
* **Compilation.** Registers live in binary, least significant bit first, on the work tapes of a
  CSLib multi-tape machine (`Turing.MultiTapeTM`). The compiler goes through a smaller *core*
  language (`LogReg.Core`) whose primitives are the ones a machine performs directly: increment
  and decrement one register, move the input head, and test a register or the input symbol under
  the head. Every primitive of this file is a core program over a few extra registers, so its
  correctness is proved on natural numbers; only the core primitives have machine-level proofs.
  The register bound `B` bounds the length of every word on the work tapes by `Nat.size B`, which
  is logarithmic in the input length under the hypothesis of `mem_LogSpace_of_exec`.

The language follows the binary register language of ATLAS pull request #31655, which
targets multi-stack machines and polynomial time, with input access and a register bound added.

## Main definitions

* `Cslib.Complexity.LogReg.Stmt`: programs over `R` registers.
* `Cslib.Complexity.LogReg.Exec`: the bounded big-step semantics.

## Main results

* `Cslib.Complexity.LogReg.Exec.bdd_left`, `Cslib.Complexity.LogReg.Exec.bdd_right`: the start
  and end of a run are bounded.
* `Cslib.Complexity.LogReg.Exec.det`: the semantics is deterministic.
-/

@[expose] public section

namespace Cslib.Complexity.LogReg

open Function

/-- **Register files.** The contents of `R` registers, each a natural number. -/
abbrev Regs (R : ℕ) := Fin R → ℕ

/-- **Bounded register files.** `Bdd B σ`: every register of `σ` holds a value below `B`. -/
def Bdd {R : ℕ} (B : ℕ) (σ : Regs R) : Prop := ∀ i, σ i < B

/-- **Input symbols as numbers.** `sym x j` codes the symbol of `x` at position `j` (counted from
`0`): `0` for `false`, `1` for `true`, and `2` when `j ≥ x.length`. -/
def sym (x : List Bool) (j : ℕ) : ℕ :=
  match x[j]? with
  | some false => 0
  | some true => 1
  | none => 2

/-- **Primitive statements.** `zero i` ($r_i := 0$), `inc i` ($r_i := r_i + 1$), `dec i`
($r_i := r_i \mathbin{\dot-} 1$), `copy i j` ($r_i := r_j$), `add i j k` ($r_i := r_j + r_k$),
`sub i j k` ($r_i := r_j \mathbin{\dot-} r_k$), `dbl i` ($r_i := 2 r_i$), `half i`
($r_i := \lfloor r_i / 2 \rfloor$), `read i j` ($r_i := \mathrm{sym}(x, r_j)$, the input symbol
at position $r_j$) and `len i` ($r_i := |x|$); operands are read before the target is written. -/
inductive Prim (R : ℕ) where
  | zero (i : Fin R)
  | inc (i : Fin R)
  | dec (i : Fin R)
  | copy (i j : Fin R)
  | add (i j k : Fin R)
  | sub (i j k : Fin R)
  | dbl (i : Fin R)
  | half (i : Fin R)
  | read (i j : Fin R)
  | len (i : Fin R)
  deriving DecidableEq

/-- **Effect of a primitive statement** on the registers, on input `x`. -/
def Prim.apply {R : ℕ} (x : List Bool) : Prim R → Regs R → Regs R
  | .zero i, σ => update σ i 0
  | .inc i, σ => update σ i (σ i + 1)
  | .dec i, σ => update σ i (σ i - 1)
  | .copy i j, σ => update σ i (σ j)
  | .add i j k, σ => update σ i (σ j + σ k)
  | .sub i j k, σ => update σ i (σ j - σ k)
  | .dbl i, σ => update σ i (2 * σ i)
  | .half i, σ => update σ i (σ i / 2)
  | .read i j, σ => update σ i (sym x (σ j))
  | .len i, σ => update σ i x.length

/-- **Branch and loop conditions.** `lt i j` tests $r_i < r_j$, `eq i j` tests $r_i = r_j$,
`odd i` tests whether $r_i$ is odd, and `not c` negates `c`. -/
inductive Cond (R : ℕ) where
  | lt (i j : Fin R)
  | eq (i j : Fin R)
  | odd (i : Fin R)
  | not (c : Cond R)
  deriving DecidableEq

/-- **Evaluation of a condition** on a register file. -/
def Cond.eval {R : ℕ} : Cond R → Regs R → Bool
  | .lt i j, σ => decide (σ i < σ j)
  | .eq i j, σ => decide (σ i = σ j)
  | .odd i, σ => σ i % 2 == 1
  | .not c, σ => !c.eval σ

/-- **Log-space register programs** over `R` registers: the empty statement, primitive statements,
sequencing, branching and while loops. -/
inductive Stmt (R : ℕ) where
  | skip
  | prim (p : Prim R)
  | seq (s u : Stmt R)
  | ite (c : Cond R) (s u : Stmt R)
  | loop (c : Cond R) (body : Stmt R)
  deriving DecidableEq

/-- **Bounded big-step semantics.** `Exec x B p σ σ'`: on input `x`, the program `p`, started with
registers `σ`, terminates with registers `σ'`, and every register file reached along the run
(before and after each primitive statement, at each evaluated condition and at the end) has all
its values below `B`. -/
inductive Exec {R : ℕ} (x : List Bool) (B : ℕ) : Stmt R → Regs R → Regs R → Prop
  | skip {σ : Regs R} : Bdd B σ → Exec x B .skip σ σ
  | prim {p : Prim R} {σ : Regs R} :
      Bdd B σ → Bdd B (p.apply x σ) → Exec x B (.prim p) σ (p.apply x σ)
  | seq {s u : Stmt R} {σ σ₁ σ₂ : Regs R} :
      Exec x B s σ σ₁ → Exec x B u σ₁ σ₂ → Exec x B (.seq s u) σ σ₂
  | iteTrue {c : Cond R} {s u : Stmt R} {σ σ' : Regs R} :
      c.eval σ = true → Exec x B s σ σ' → Exec x B (.ite c s u) σ σ'
  | iteFalse {c : Cond R} {s u : Stmt R} {σ σ' : Regs R} :
      c.eval σ = false → Exec x B u σ σ' → Exec x B (.ite c s u) σ σ'
  | loopFalse {c : Cond R} {body : Stmt R} {σ : Regs R} :
      Bdd B σ → c.eval σ = false → Exec x B (.loop c body) σ σ
  | loopTrue {c : Cond R} {body : Stmt R} {σ σ₁ σ₂ : Regs R} :
      c.eval σ = true → Exec x B body σ σ₁ → Exec x B (.loop c body) σ₁ σ₂ →
        Exec x B (.loop c body) σ σ₂

namespace Exec

variable {R : ℕ} {x : List Bool} {B : ℕ} {p : Stmt R} {σ σ' : Regs R}

/-- **Runs start bounded.** If `Exec x B p σ σ'`, then every register of `σ` is below `B`. -/
theorem bdd_left (h : Exec x B p σ σ') : Bdd B σ := by
  induction h with
  | skip h => exact h
  | prim h _ => exact h
  | seq _ _ ih _ => exact ih
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | loopFalse h _ => exact h
  | loopTrue _ _ _ ih _ => exact ih

/-- **Runs end bounded.** If `Exec x B p σ σ'`, then every register of `σ'` is below `B`. -/
theorem bdd_right (h : Exec x B p σ σ') : Bdd B σ' := by
  induction h with
  | skip h => exact h
  | prim _ h => exact h
  | seq _ _ _ ih => exact ih
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | loopFalse h _ => exact h
  | loopTrue _ _ _ _ ih => exact ih

/-- **Determinism.** If `Exec x B p σ σ₁` and `Exec x B p σ σ₂`, then `σ₁ = σ₂`. -/
theorem det {σ₁ σ₂ : Regs R} (h₁ : Exec x B p σ σ₁) (h₂ : Exec x B p σ σ₂) : σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | skip => cases h₂; rfl
  | prim => cases h₂; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₂₁ h₂₂ => exact ih₂ ((ih₁ h₂₁) ▸ h₂₂)
  | iteTrue hc _ ih =>
    cases h₂ with
    | iteTrue _ h => exact ih h
    | iteFalse hc' _ => simp_all
  | iteFalse hc _ ih =>
    cases h₂ with
    | iteTrue hc' _ => simp_all
    | iteFalse _ h => exact ih h
  | loopFalse _ hc =>
    cases h₂ with
    | loopFalse => rfl
    | loopTrue hc' _ _ => simp_all
  | loopTrue hc _ _ ih₁ ih₂ =>
    cases h₂ with
    | loopFalse _ hc' => simp_all
    | loopTrue _ h₂₁ h₂₂ => exact ih₂ ((ih₁ h₂₁) ▸ h₂₂)

end Exec

/-- **Input symbols are at most `2`.** For every input `x` and position `j`, `sym x j ≤ 2`. -/
theorem sym_le_two (x : List Bool) (j : ℕ) : sym x j ≤ 2 := by
  unfold sym; split <;> omega

/-- **Input bits from symbols.** Halving tells a bit from the end marker: the value
`if sym x a / 2 = 0 then sym x a else 0` is the bit of `x` at position `a` as `0` or `1`, and `0`
past the end. -/
theorem sym_bit (x : List Bool) (a : ℕ) :
    (if sym x a / 2 = 0 then sym x a else 0) = (x.getD a false).toNat := by
  unfold sym
  rw [List.getD_eq_getElem?_getD]
  cases x[a]? with
  | none => rfl
  | some b => cases b <;> rfl

end Cslib.Complexity.LogReg
