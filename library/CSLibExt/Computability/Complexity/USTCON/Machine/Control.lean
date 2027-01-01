/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Register

/-! # Structured control for register programs

Sequencing, branching and loops supply finite labels to the existing register instructions;
they do not extend the machine's instruction set. Invalid instruction addresses reject.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open Cslib.Complexity.FOTC.Internal

/-- **Two-exit instruction template.** Given two destination labels, choose one register
instruction. For an ordinary operation the exits are success and failure; for a test they are
the true and false continuations. Neither continuation can inspect the machine configuration. -/
abbrev Op (R : ℕ) := {Q : Type} → Q → Q → RegInst R Q

/-- **Structured register control.** A finite syntax tree sequences operations, branches on
a register test, or loops while a test succeeds. Its instruction addresses do not depend on
the machine's input. -/
inductive Code (R : ℕ) where
  | atom (op : Op R)
  | seq (first second : Code R)
  | branch (test : Op R) (yes no : Code R)
  | loop (test : Op R) (body : Code R)

namespace Code

variable {R : ℕ}

/-- **Size of a control tree.** Count one address for each operation or test. A sequence
uses only the addresses of its children. -/
def slots : Code R → ℕ
  | .atom _ => 1
  | .seq a b => a.slots + b.slots
  | .branch _ a b => 1 + a.slots + b.slots
  | .loop _ a => 1 + a.slots

/-- **Instruction at a control-tree address.** Descend to the operation at the given offset,
using the supplied labeling of local addresses, normal continuation and rejecting exit.
The body of a loop returns to the loop's test. -/
def fetch {Q : Type} : Code R → ℕ → (ℕ → Q) → Q → Q → RegInst R Q
  | .atom f, _, _, next, bad => f next bad
  | .seq a b, pc, lab, next, bad =>
    if pc < a.slots then fetch a pc lab (lab a.slots) bad
    else fetch b (pc - a.slots) (fun i => lab (a.slots + i)) next bad
  | .branch f a _, 0, lab, _, _ => f (lab 1) (lab (1 + a.slots))
  | .branch _ a b, pc + 1, lab, next, bad =>
    if pc < a.slots then fetch a pc (fun i => lab (1 + i)) next bad
    else fetch b (pc - a.slots) (fun i => lab (1 + a.slots + i)) next bad
  | .loop f _, 0, lab, next, _ => f (lab 1) next
  | .loop _ body, pc + 1, lab, _, bad => fetch body pc (fun i => lab (1 + i)) (lab 0) bad

/-- **Assembling a register program.** A tree with $s$ instruction addresses uses labels
$0,\ldots,s$, starts at zero, and sends normal fall-through or an invalid address to the
rejecting label $s$. -/
def program (code : Code R) : RegProg R (Fin (code.slots + 1)) where
  start := 0
  inst pc :=
    let label (j : ℕ) : Fin (code.slots + 1) := ⟨min j code.slots, by omega⟩
    if pc.val < code.slots then code.fetch pc.val label (label code.slots) (label code.slots)
    else .reject

end Code

end Cslib.Complexity.USTCON.Machine
