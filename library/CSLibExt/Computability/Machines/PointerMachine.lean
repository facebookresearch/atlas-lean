/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Function.Basic

/-!
# Pointer machines

A pointer machine works on a memory of records. Each record has finitely many named pointer
fields, each null or pointing to a record, and finitely many named scalar fields. The machine has
finitely many pointer registers and scalar registers, and runs a program of instructions that
load a field into a register, store a register into a field, allocate a fresh record, copy
registers, branch on pointer tests and on primitive scalar predicates, apply primitive scalar
operations, jump and halt. No instruction computes with pointers: a record is reached only by
following pointers. Every executed instruction costs one unit, recorded in a counter that never
affects control.

Records are numbered in the order of allocation, but no instruction lets a program read, choose
or compute with such a number; the numbers only give the records their identities.

## References

- [E. Demaine, *6.851 Advanced Data Structures, Lecture 01* (§2.1, p. 1)][demaine2012advancedds1]
- [A. L. Buchsbaum, L. Georgiadis, H. Kaplan, A. Rogers, R. E. Tarjan and J. R. Westbrook,
  *Linear-time pointer-machine algorithms for path-evaluation problems on trees and graphs*
  (§1, p. 2)][buchsbaum2006pointermachine]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Computability.Machines.PointerMachine

-- The shape of a pointer machine: its field and register names, its scalars and its primitive
-- scalar operations and predicates, each with its arity.
@[nolint docBlame]
structure Signature where
  PtrField : Type
  ScalarField : Type
  PtrReg : Type
  ScalarReg : Type
  Scalar : Type
  blank : Scalar
  Op : Type
  opArity : Op → ℕ
  evalOp : (o : Op) → (Fin (opArity o) → Scalar) → Scalar
  Pred : Type
  predArity : Pred → ℕ
  evalPred : (q : Pred) → (Fin (predArity q) → Scalar) → Bool
  [finitePtrField : Finite PtrField]
  [finiteScalarField : Finite ScalarField]
  [finitePtrReg : Finite PtrReg]
  [finiteScalarReg : Finite ScalarReg]
  [decEqPtrField : DecidableEq PtrField]
  [decEqScalarField : DecidableEq ScalarField]
  [decEqPtrReg : DecidableEq PtrReg]
  [decEqScalarReg : DecidableEq ScalarReg]

attribute [instance] Signature.finitePtrField Signature.finiteScalarField Signature.finitePtrReg
  Signature.finiteScalarReg Signature.decEqPtrField Signature.decEqScalarField
  Signature.decEqPtrReg Signature.decEqScalarReg

-- The instructions of a pointer machine. A jump target is an index into the program.
@[nolint docBlame]
inductive Instr (σ : Signature) where
  | loadPtr (dst src : σ.PtrReg) (f : σ.PtrField)
  | loadScalar (dst : σ.ScalarReg) (src : σ.PtrReg) (f : σ.ScalarField)
  | storePtr (dst : σ.PtrReg) (f : σ.PtrField) (src : σ.PtrReg)
  | storeScalar (dst : σ.PtrReg) (f : σ.ScalarField) (src : σ.ScalarReg)
  | alloc (dst : σ.PtrReg)
  | copyPtr (dst src : σ.PtrReg)
  | copyScalar (dst src : σ.ScalarReg)
  | ifNull (r : σ.PtrReg) (target : ℕ)
  | ifEq (r s : σ.PtrReg) (target : ℕ)
  | ifPred (q : σ.Pred) (args : Fin (σ.predArity q) → σ.ScalarReg) (target : ℕ)
  | op (dst : σ.ScalarReg) (o : σ.Op) (args : Fin (σ.opArity o) → σ.ScalarReg)
  | jump (target : ℕ)
  | halt

-- A configuration: the program counter, the registers, the records allocated so far (numbered
-- `0, …, size - 1`) with their fields, the cost so far and whether the machine has halted. A
-- pointer is `none` (null) or `some a`, which points to record `a`.
@[nolint docBlame]
structure Config (σ : Signature) where
  pc : ℕ
  ptrReg : σ.PtrReg → Option ℕ
  scalarReg : σ.ScalarReg → σ.Scalar
  size : ℕ
  ptrField : ℕ → σ.PtrField → Option ℕ
  scalarField : ℕ → σ.ScalarField → σ.Scalar
  cost : ℕ
  halted : Bool

variable {σ : Signature}

-- The record a pointer points to, if it is not null and points to an allocated record.
@[nolint docBlame]
def Config.deref (c : Config σ) : Option ℕ → Option ℕ
  | some a => if a < c.size then some a else none
  | none => none

/-- **Pointer machine.**
Fix finite sets, each with decidable equality, of pointer field names $F_p$, scalar field names
$F_s$, pointer registers $R_p$ and scalar registers $R_s$; a set of scalars with a blank scalar
$b$; primitive scalar operations $o$, each of an arity $k_o$ and a function from $k_o$ scalars to
a scalar; and primitive scalar predicates $q$, each of an arity $k_q$ and a function from $k_q$
scalars to true or false. A configuration holds a program counter, the contents of
the registers, the records $0, \dots, n - 1$ allocated so far, each with one pointer per name in
$F_p$ and one scalar per name in $F_s$, a cost counter and a halted flag. A pointer is null or
points to a record. One step of a program $P$, a list of instructions indexed from $0$, is as
follows.

- A halted configuration is left as it is.
- Otherwise the instruction at the program counter runs, adds $1$ to the cost and, except for
  `halt` and a jump that is taken, advances the program counter by $1$:
  - `loadPtr d s f`, `loadScalar d s f`: copy field $f$ of the record that pointer register $s$
    points to into register $d$;
  - `storePtr d f s`, `storeScalar d f s`: copy register $s$ into field $f$ of the record that
    pointer register $d$ points to;
  - `alloc d`: add a record $n$, with null pointer fields and blank scalar fields, and point $d$
    to it;
  - `copyPtr d s`, `copyScalar d s`: copy register $s$ into register $d$ of the same kind;
  - `ifNull r t`: jump to instruction $t$ if pointer register $r$ is null;
  - `ifEq r s t`: jump to instruction $t$ if pointer registers $r$ and $s$ are equal, that is,
    both null or both pointing to the same record;
  - `ifPred q a t`: jump to instruction $t$ if $q$ holds of the scalar registers
    $a_1, \dots, a_{k_q}$;
  - `op d o a`: set scalar register $d$ to the value of $o$ at the scalar registers
    $a_1, \dots, a_{k_o}$;
  - `jump t`: jump to instruction $t$;
  - `halt`: set the halted flag, leaving the program counter as it is.
- The step fails (`none`) when the program counter is outside $P$, or a load or a store goes
  through a pointer that is null or points to no allocated record.

No instruction forms or compares record numbers other than by the equality test of `ifEq`, so a
record is reached only by following pointers, and every executed instruction costs one unit.

Source: [E. Demaine, *6.851 Advanced Data Structures, Lecture 01*
(§2.1, p. 1)][demaine2012advancedds1] describes the model as records of bounded size whose
entries are data or pointers, with allocating a record, reading and writing a field, and data
operations among its primitive operations.
[A. L. Buchsbaum et al., *Linear-time pointer-machine algorithms for path-evaluation problems on
trees and graphs* (§1, p. 2)][buchsbaum2006pointermachine] list comparisons and arithmetic on
data, dereferencing and pointer equality tests, and exclude pointer arithmetic. The registers,
the branch instructions, the failure cases and the cost counter are the presentation fixed here. -/
def step (P : List (Instr σ)) (c : Config σ) : Option (Config σ) :=
  if c.halted then some c else
  match P[c.pc]? with
  | none => none
  | some .halt => some { c with halted := true, cost := c.cost + 1 }
  | some (.loadPtr d s f) => (c.deref (c.ptrReg s)).map fun a =>
      { c with ptrReg := Function.update c.ptrReg d (c.ptrField a f),
               pc := c.pc + 1, cost := c.cost + 1 }
  | some (.loadScalar d s f) => (c.deref (c.ptrReg s)).map fun a =>
      { c with scalarReg := Function.update c.scalarReg d (c.scalarField a f),
               pc := c.pc + 1, cost := c.cost + 1 }
  | some (.storePtr d f s) => (c.deref (c.ptrReg d)).map fun a =>
      { c with ptrField := Function.update c.ptrField a
                 (Function.update (c.ptrField a) f (c.ptrReg s)),
               pc := c.pc + 1, cost := c.cost + 1 }
  | some (.storeScalar d f s) => (c.deref (c.ptrReg d)).map fun a =>
      { c with scalarField := Function.update c.scalarField a
                 (Function.update (c.scalarField a) f (c.scalarReg s)),
               pc := c.pc + 1, cost := c.cost + 1 }
  | some (.alloc d) => some
      { c with ptrReg := Function.update c.ptrReg d (some c.size),
               size := c.size + 1,
               ptrField := Function.update c.ptrField c.size (fun _ => none),
               scalarField := Function.update c.scalarField c.size (fun _ => σ.blank),
               pc := c.pc + 1, cost := c.cost + 1 }
  | some (.copyPtr d s) => some
      { c with ptrReg := Function.update c.ptrReg d (c.ptrReg s),
               pc := c.pc + 1, cost := c.cost + 1 }
  | some (.copyScalar d s) => some
      { c with scalarReg := Function.update c.scalarReg d (c.scalarReg s),
               pc := c.pc + 1, cost := c.cost + 1 }
  | some (.ifNull r t) => some
      { c with pc := if c.ptrReg r = none then t else c.pc + 1, cost := c.cost + 1 }
  | some (.ifEq r s t) => some
      { c with pc := if c.ptrReg r = c.ptrReg s then t else c.pc + 1, cost := c.cost + 1 }
  | some (.ifPred q a t) => some
      { c with pc := if σ.evalPred q (c.scalarReg ∘ a) then t else c.pc + 1,
               cost := c.cost + 1 }
  | some (.op d o a) => some
      { c with scalarReg := Function.update c.scalarReg d (σ.evalOp o (c.scalarReg ∘ a)),
               pc := c.pc + 1, cost := c.cost + 1 }
  | some (.jump t) => some { c with pc := t, cost := c.cost + 1 }

-- Run a program for `n` steps, failing if a step fails.
@[nolint docBlame]
def run (P : List (Instr σ)) : ℕ → Config σ → Option (Config σ)
  | 0, c => some c
  | n + 1, c => (step P c).bind (run P n)

theorem step_of_halted (P : List (Instr σ)) {c : Config σ} (h : c.halted = true) :
    step P c = some c := by
  simp [step, h]

-- Each instruction a step executes adds exactly one unit to the cost.
theorem cost_step {P : List (Instr σ)} {c c' : Config σ} (hc : c.halted = false)
    (h : step P c = some c') : c'.cost = c.cost + 1 := by
  unfold step at h
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  all_goals
    first
    | (cases h; rfl)
    | (obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl)

end Cslib.Computability.Machines.PointerMachine
