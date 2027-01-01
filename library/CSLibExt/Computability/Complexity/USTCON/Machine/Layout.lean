/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Frame
import Mathlib.Tactic

/-! # Checking instruction addresses for the structured walk program

Uniform instruction templates change only their destinations under relabeling. The layout
predicates locate each subblock in the assembled program, and the instruction budget is a
polynomial in local loop fuel built from the costs of atoms, branches, sequences and loops.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open Cslib.Complexity.FOTC.Internal

variable {R : ℕ} {L : Type}

/-- **Relabel a register instruction.** Apply the map to all continuation labels, without
changing the primitive operation, its operands or any halt. -/
def relabelInst {A B : Type} (f : A → B) : RegInst R A → RegInst R B
  | .accept => .accept | .reject => .reject
  | .zero i q => .zero i (f q)
  | .inc i y n => .inc i (f y) (f n)
  | .copy i j q => .copy i j (f q)
  | .eq i j y n => .eq i j (f y) (f n)
  | .lt i j y n => .lt i j (f y) (f n)
  | .guess i q => .guess i (f q)
  | .inMoveLeft q => .inMoveLeft (f q)
  | .inMoveRight q => .inMoveRight (f q)
  | .inBranch b l h => .inBranch (f b) (f l) (f h)
  | .parseN i q => .parseN i (f q)

/-- **Uniform two-exit instruction.** Specializing the two Boolean exits to any two labels
relabels only the instruction's destinations. -/
def UniformOp (op : Op R) : Prop :=
  ∀ (Q : Type) (y n : Q), op y n = relabelInst (fun b : Bool => if b then y else n) (op true false)

/-- **Uniform control tree.** Every operation or test in the tree is uniform in its two
continuations. -/
def Code.Uniform : Code R → Prop
  | .atom op => UniformOp (@op)
  | .seq a b => a.Uniform ∧ b.Uniform
  | .branch op a b => UniformOp (@op) ∧ a.Uniform ∧ b.Uniform
  | .loop op a => UniformOp (@op) ∧ a.Uniform

/-- **Layout of an assembled block.** The program at every in-range local instruction address
contains precisely the instruction selected by the tree, with the given exits. -/
def Code.LaidOut (code : Code R) (P : RegProg R L) (lab : ℕ → L) (next bad : L) : Prop :=
  ∀ i < code.slots, P.inst (lab i) = code.fetch i lab next bad

/-- **Every instruction tree occupies at least one address.** -/
theorem Code.slots_pos (c : Code R) : 0 < c.slots := by
  induction c <;> simp_all [slots]

/-- **The first child of a sequence falls through to the second child.** -/
theorem Code.LaidOut.seqLeft {a b : Code R} {P : RegProg R L} {lab : ℕ → L} {next bad : L}
    (h : (seq a b).LaidOut P lab next bad) : a.LaidOut P lab (lab a.slots) bad := by
  intro i hi
  simpa only [fetch, hi, ite_true] using h i (by simp [slots]; omega)

/-- **The second child of a sequence inherits the outer exits.** -/
theorem Code.LaidOut.seqRight {a b : Code R} {P : RegProg R L} {lab : ℕ → L} {next bad : L}
    (h : (seq a b).LaidOut P lab next bad) : b.LaidOut P (fun i => lab (a.slots + i)) next bad := by
  intro i hi
  simpa only [fetch, Nat.not_lt_of_ge (Nat.le_add_right a.slots i), ite_false,
    Nat.add_sub_cancel_left] using h (a.slots + i) (by simp [slots, hi])

/-- **The positive arm starts just after the test.** -/
theorem Code.LaidOut.yes {op : Op R} {a b : Code R} {P : RegProg R L} {lab : ℕ → L} {n d : L}
    (h : (branch (@op) a b).LaidOut P lab n d) : a.LaidOut P (fun i => lab (1 + i)) n d := by
  intro i hi
  simpa only [fetch, hi, ite_true, Nat.succ_eq_add_one, Nat.add_comm i 1] using
    h (i + 1) (by simp [slots]; omega)

/-- **The negative arm starts after the test and the entire positive arm.** -/
theorem Code.LaidOut.no {op : Op R} {a b : Code R} {P : RegProg R L} {lab : ℕ → L} {n d : L}
    (h : (branch (@op) a b).LaidOut P lab n d) :
    b.LaidOut P (fun i => lab (1 + a.slots + i)) n d := by
  intro i hi
  have eq : a.slots + i + 1 = 1 + a.slots + i := by omega
  have bound : a.slots + i + 1 < (branch (@op) a b).slots := by simp [slots]; omega
  simpa only [fetch, Nat.not_lt_of_ge (Nat.le_add_right a.slots i), ite_false,
    Nat.add_sub_cancel_left, eq] using h (a.slots + i + 1) bound

/-- **A completed loop body returns to the guard address.** -/
theorem Code.LaidOut.loopBody {op : Op R} {a : Code R} {P : RegProg R L} {lab : ℕ → L} {n d : L}
    (h : (loop (@op) a).LaidOut P lab n d) : a.LaidOut P (fun i => lab (1 + i)) (lab 0) d := by
  intro i hi
  simpa only [fetch, Nat.add_comm i 1] using h (i + 1) (by simp [slots]; omega)

/-- **Lifting a label map to an evaluator outcome.** Only the label of a continuing execution
is mapped; a halt keeps its bit and the data frame is preserved. -/
def renameExit {A B : Type} {x : List Bool} (f : A → B) :
    Exit (A × Frame R x) → Exit (B × Frame R x)
  | .error b => .error b
  | .ok (q, s) => .ok (f q, s)

/-- **Relabeling a register instruction relabels only its evaluator result.** -/
theorem tick_relabel {A B : Type} (f : A → B) {x : List Bool} (r : ℕ → Bool) (s : Frame R x)
    (i : RegInst R A) : tick r s (relabelInst f i) = (tick r s i).map (renameExit f) := by
  cases i <;> simp only [relabelInst, tick, Option.map_some, Option.map_none, renameExit]
  all_goals split <;> rfl

/-- **Instruction budget for local loop fuel.** As a polynomial in the guard fuel, an atom
costs two instructions (one can jump to rejection); sequence adds the costs; a branch pays
one plus both body bounds; a loop pays its fuel times one plus its body bound. -/
noncomputable def Code.bill : Code R → Polynomial ℕ
  | .atom _ => 2
  | .seq a b => a.bill + b.bill
  | .branch _ a b => 1 + a.bill + b.bill
  | .loop _ a => Polynomial.X * (1 + a.bill)

end Cslib.Complexity.USTCON.Machine
