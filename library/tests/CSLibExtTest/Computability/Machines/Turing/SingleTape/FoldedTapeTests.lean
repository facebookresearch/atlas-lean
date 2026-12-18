/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.SingleTape.FoldedTape
public meta import CSLibExt.Computability.Machines.Turing.SingleTape.FoldedTape

/-!
# A run across the fold in both directions

The source head visits `0, -1, -2, -1, 0, 0, -1` and halts. The transitions check the source
symbol before proceeding, so reading the inactive track at a crossing changes the run.
-/

open Turing Cslib.Turing Cslib.Turing.SingleTapeTM.FoldedTape

namespace CSLibExtTest.FoldedTape

/-- **Test machine visiting both sides.** A six-instruction run with two erasures, a stationary
write and a final left move into the halted state. -/
public abbrev machine : SingleTapeTM Bool where
  State := Fin 6
  q₀ := 0
  tr
    | 0, some true => (⟨some false, some .left⟩, some 1)
    | 1, none => (⟨some true, some .left⟩, some 2)
    | 2, none => (⟨some true, some .right⟩, some 3)
    | 3, some true => (⟨none, some .right⟩, some 4)
    | 4, some false => (⟨some true, none⟩, some 5)
    | 5, some true => (⟨none, some .left⟩, none)
    | _, a => (⟨a, none⟩, none)

private def run : ℕ → Option (HalfCfg (Control machine) (Cell Bool))
  | 0 => some (encode machine 0 (machine.initCfg [true, false]))
  | n + 1 => (run n).bind (HalfCfg.step (transition machine))

-- Physical positions and orientations, not just the source head's logical path.
#guard (List.range 7).map (fun n ↦ (run n).map fun c ↦ (c.pos, c.state.2)) =
  [some (0, false), some (0, true), some (1, true), some (0, true),
   some (0, false), some (0, false), some (0, true)]

-- Writes to either track at zero preserve the other; the final crossing erases the last
-- nonblank at zero without losing the end marker or the orientation of the halted head.
#guard (run 2).map (fun c ↦ c.tape 0) = some (true, some false, some true)
#guard (run 4).map (fun c ↦ c.tape 0) = some (true, some false, none)
#guard (run 6).map (fun c ↦ (c.state, c.tape 0)) = some ((none, true), true, none, none)
#guard (run 6).map (fun c ↦ c.tape 1) = some (false, some false, some true)
#guard (run 6).map (fun c ↦ c.tape 2) = some (false, none, none)
#guard (run 7).isNone

-- Cardinalities include the blank on each source track and the halted source state.
example : Fintype.card (Control machine) = 14 := by simp [Control, machine]
example : Fintype.card (Cell Bool) = 18 := by simp [Cell]

end CSLibExtTest.FoldedTape
