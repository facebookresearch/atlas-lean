/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.TuringMachine.Translation.TM0ToTwoStacks
meta import MathlibExt.Computability.TuringMachine.Translation.TM0ToTwoStacks

open Turing Turing.TM0ToTwoStacks

-- Count even reads as stack accesses. A single native target instruction cannot touch
-- either stack twice, or touch both, regardless of the source transition table.
private def accesses {Γ Q : Type} : TM2.Stmt (fun _ : Bool => Γ) (Label Γ Q) (Q × Option Γ) → ℕ
  | .push _ _ s | .pop _ _ s | .peek _ _ s => accesses s + 1
  | .load _ s => accesses s
  | .branch _ s t => max (accesses s) (accesses t)
  | .goto _ | .halt => 0

example {Γ Q : Type} [Inhabited Γ] [Inhabited Q] (M : TM0.Machine Γ Q) (pc : Label Γ Q) :
    accesses (program M pc) ≤ 1 := by cases pc <;> simp [program, dispatch, accesses]

-- Travel off the left edge of the input, write a mark there, then return to the input and
-- cross an explicitly stored blank. A different initial symbol halts immediately in state 0.
private def excursion : TM0.Machine (Fin 3) (Fin 7) := fun q a => match q.val, a.val with
  | 0, 1 => some (1, .move .left)
  | 1, 0 => some (2, .write 2)
  | 2, 2 => some (3, .move .right)
  | 3, 1 => some (4, .move .right)
  | 4, 0 => some (5, .write 1)
  | 5, 1 => some (6, .move .right)
  | _, _ => none

private abbrev M := twoStackSimulator excursion

private def execute (w : List (Fin 3)) (n : ℕ) : Option M.Cfg :=
  (fun d : Option M.Cfg => d.bind M.step)^[n] (some (initList M w.reverse))

#guard ((execute [1, 0, 2] 18).map fun c =>
  (c.l.isNone, c.var, c.stk false, c.stk true)) == some (true, (6, some 2), [1, 1, 2], [])
#guard (execute [1, 0, 2] 19).isNone
#guard ((execute [] 2).map fun c => (c.l.isNone, c.var)) == some (true, (0, none))
#guard ((execute [2, 1] 6).map fun c => (c.l.isNone, c.var)) == some (true, (0, some 2))
