/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.CounterMachines
public import Mathlib.Logic.Relation

/-!
# Two-register Minsky programs

`Step` and `Reaches` give the two relations specified by `twoRegisterProgramReachability`.
They use the states and instructions of `CounterMachines`, but not its list-based evaluator.
-/

@[expose] public section

namespace Cslib.Decidability.Minsky

/-- A natural-number label and two natural-number registers, with all higher registers zero. -/
abbrev Configuration := {s : CounterState // ∀ r : ℕ, 2 ≤ r → s.regs r = 0}

/-- A finite set of labelled increments and conditional decrements on registers 0 and 1,
with at most one instruction per source label. -/
abbrev Program :=
  {p : Finset (ℕ × CounterInstr × ℕ) //
    (∀ i ∈ p, match i.2.1 with
      | .inc r | .jz r _ => r < 2
      | .dec _ => False) ∧
    ∀ i ∈ p, ∀ j ∈ p, i.1 = j.1 → i = j}

/-- `Step P a b` executes one instruction of `P` at the label of `a` to produce `b`.
`(s, .inc r, t)` increments `r` and goes to `t`. `(s, .jz r t₀, t)` jumps to `t₀` without
changing registers if `r` is zero; otherwise it decrements `r` and goes to `t`. The other
register is unchanged. A missing label admits no step. -/
def Step (P : Program) (a b : Configuration) : Prop :=
  (∃ (r : Fin 2) (t : ℕ), (a.val.pc, .inc r.val, t) ∈ P.val ∧
    b.val.pc = t ∧ b.val.regs = Function.update a.val.regs r.val (a.val.regs r.val + 1)) ∨
  (∃ (r : Fin 2) (t t₀ : ℕ), (a.val.pc, .jz r.val t₀, t) ∈ P.val ∧
    if a.val.regs r.val = 0 then b.val.pc = t₀ ∧ b.val.regs = a.val.regs
    else b.val.pc = t ∧ b.val.regs = Function.update a.val.regs r.val (a.val.regs r.val - 1))

/-- `P` takes `a` to `b` in finitely many atomic steps, possibly none. -/
def Reaches (P : Program) (a b : Configuration) : Prop :=
  Relation.ReflTransGen (Step P) a b

/-- **Two-register Minsky programs and finite-run reachability.** A configuration has a
natural-number instruction label and two natural-number register contents, represented by
`CounterState` with all registers other than `0` and `1` fixed at zero. This representation
keeps exactly the three coordinates of the source's configuration triple.

A program is a finite set of instructions, with at most one per source label. An increment
instruction at label `s`, encoded by `(s, .inc r, t)`, increases register `r` by one and goes
to `t`. A combined test and decrement, encoded by `(s, .jz r t₀, t)`, goes to `t₀` with
unchanged registers if `r` contains zero; otherwise it decrements `r` and goes to `t`. In
both cases the other register is unchanged. Each form acts on either of the two registers.
A label with no instruction has no outgoing step. These are atomic labelled transfers, not
steps of the indexed-list counter-machine evaluator.

Reachability is the reflexive transitive closure of this step relation: a finite run may have
zero steps. No initial label, final label, or undecidability result is imposed.

Source: F. Wolter and M. Zakharyaschev, *Undecidability of the unification and admissibility
problems for modal and description logics*, ACM Transactions on Computational Logic 9(4),
article 25 (2008), https://doi.org/10.1145/1380572.1380574. The March 2007 accepted manuscript,
§2, pp. 4–5, gives the instruction forms, determinism, and reachability, crediting Minsky's
1961 register-machine model. -/
public def twoRegisterProgramReachability :
    let Configuration := {s : CounterState // ∀ r : ℕ, 2 ≤ r → s.regs r = 0}
    let Instruction := ℕ × CounterInstr × ℕ
    let Program := {p : Finset Instruction //
      (∀ i ∈ p, match i.2.1 with
        | .inc r | .jz r _ => r < 2
        | .dec _ => False) ∧
      ∀ i ∈ p, ∀ j ∈ p, i.1 = j.1 → i = j}
    { rel : (Program → Configuration → Configuration → Prop) ×
        (Program → Configuration → Configuration → Prop) //
      (∀ (P : Program) (a b : Configuration), rel.1 P a b ↔
        (∃ (r : Fin 2) (t : ℕ), (a.val.pc, .inc r.val, t) ∈ P.val ∧
          b.val.pc = t ∧ b.val.regs = Function.update a.val.regs r.val (a.val.regs r.val + 1)) ∨
        (∃ (r : Fin 2) (t t₀ : ℕ), (a.val.pc, .jz r.val t₀, t) ∈ P.val ∧
          if a.val.regs r.val = 0 then b.val.pc = t₀ ∧ b.val.regs = a.val.regs
          else b.val.pc = t ∧ b.val.regs = Function.update a.val.regs r.val
            (a.val.regs r.val - 1))) ∧
      (∀ P a b, rel.2 P a b ↔ Relation.ReflTransGen (rel.1 P) a b) } :=
  ⟨(Step, Reaches), fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

end Cslib.Decidability.Minsky
