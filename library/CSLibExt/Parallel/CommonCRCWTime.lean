/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.PRAM

/-!
# Parallel time and work on a common CRCW PRAM

`UnitOp` describes a single processor operation. `CommonCRCWRun` relates a finite schedule
and initial shared memory and registers to their final contents, parallel time and work.
-/

public section

namespace Cslib.Parallel.PRAM

/-- A processor operation occupies one round. It transfers one word from shared address $a$
into local register $r$, transfers one word from $r$ to $a$, or executes a primitive from a
set $I$ of local operations. Addresses and register indices are natural numbers.

Source: [U. Vishkin, *Thinking in Parallel: Some Basic Data-Parallel Algorithms and Techniques*
(§2.1, pp. 8–9)][vishkin2010thinking] (not read; unverified). -/
inductive UnitOp (I : Type*) where
  | read (a r : ℕ)
  | write (r a : ℕ)
  | localOp (op : I)

/-- A run on $p > 0$ processors with words in $A$, shared memory indexed by natural numbers
and a separate register file indexed by natural numbers for each processor. Each local
primitive in $I$ acts on one register file according to a fixed interpretation.

A finite schedule specifies how each processor chooses an action from its registers at the
start of each round: it may idle, read into a register, write from a register or execute one
local primitive. A read changes only the destination register. Writing and idling leave the
processor's registers unchanged. Multiple shared accesses by one processor require separate
rounds. Concurrent reads see the old memory. All writers to any one address must agree; their
common word replaces its contents. Unwritten cells retain their values.

The run records initial and final memory and registers. Parallel time counts rounds; work
sums the active processor counts over them. An all-idle round costs one step and no work.
The empty schedule leaves the state unchanged and costs zero time and work.

Source: [U. Vishkin, *Thinking in Parallel: Some Basic Data-Parallel Algorithms and Techniques*
(§2.1, pp. 8–9; §2.2, pp. 12–13; §8.1, pp. 53–54)][vishkin2010thinking] (not read; unverified);
[D. R. Karger, *6.854 Advanced Algorithms: Parallel Algorithms*
(first PRAM paragraph)][karger2020parallel] (not read; unverified). -/
inductive CommonCRCWRun {A I : Type*} {p : ℕ} (eval : I → (ℕ → A) → ℕ → A) :
    List (Fin p → (ℕ → A) → Option (UnitOp I)) →
    (ℕ → A) → (Fin p → ℕ → A) → (ℕ → A) → (Fin p → ℕ → A) → ℕ → ℕ → Prop where
  | nil (hp : 0 < p) (mem : ℕ → A) (regs : Fin p → ℕ → A) :
      CommonCRCWRun eval [] mem regs mem regs 0 0
  | cons {round : Fin p → (ℕ → A) → Option (UnitOp I)}
      {rest : List (Fin p → (ℕ → A) → Option (UnitOp I))}
      {mem out : ℕ → A} {regs final : Fin p → ℕ → A} {time work : ℕ}
      {writes : PramProg A p}
      -- Only the write resolver uses this projection. Its dummy read is ignored, not an access.
      (hw : writes = {
        readAddr := fun _ => 0
        compute := fun i _ => match round i (regs i) with
          | some (.write r _) => regs i r
          | _ => regs i 0
        writeAddr := fun i => match round i (regs i) with
          | some (.write _ a) => some a
          | _ => none })
      (legal : CommonLegal mem writes)
      (tail : CommonCRCWRun eval rest (stepCRCW mem writes)
        (fun i => match round i (regs i) with
          | some (.read a r) => Function.update (regs i) r (mem a)
          | some (.localOp op) => eval op (regs i)
          | _ => regs i) out final time work) :
      CommonCRCWRun eval (round :: rest) mem regs out final (time + 1)
        ((Finset.univ.filter fun i => (round i (regs i)).isSome).card + work)

end Cslib.Parallel.PRAM
