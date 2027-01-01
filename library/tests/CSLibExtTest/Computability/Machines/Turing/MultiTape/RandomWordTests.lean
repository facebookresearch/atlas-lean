/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.MultiTape.RandomWord

/-!
# Tests for random-tape machines on a finite random word

A machine that copies its first random bit to the output and halts: it needs one step, it sees a
blank on the empty random word, and it ignores everything after the first cell.
-/

open Turing Cslib.Turing Cslib.Turing.RandomTapeTM

namespace CSLibExtTest.RandomWord

-- One transition: copy the random bit under the head, if any, and halt.
private def copyBit : RandomTapeTM 0 1 where
  start := 0
  transition _ _ v := ⟨0, fun _ ↦ (none, 0), v 0, none⟩
  readOnly _ _ _ := rfl

private theorem copyBit_output (x w : List Bool) :
    copyBit.outputWithin x w 1 = some (w.take 1) := by
  rw [outputWithin_eq_some_iff, runWord, Cslib.Turing.MultiTapeTM.runFrom_ofTr]
  refine ⟨rfl, ?_⟩
  cases w <;> rfl

-- A run starts in a state that is not halted.
example (x w : List Bool) : copyBit.outputWithin x w 0 = none := rfl

example (x : List Bool) (b : Bool) (w : List Bool) :
    copyBit.outputWithin x (b :: w) 1 = some [b] := by
  simp [copyBit_output]

-- The output persists after the machine has halted.
example (x w : List Bool) (t : ℕ) : copyBit.outputWithin x w (t + 1) = some (w.take 1) :=
  copyBit.outputWithin_mono (Nat.le_add_left 1 t) (copyBit_output x w)

-- The empty random word is a blank random tape: the deterministic machine prints nothing.
example (x : List Bool) :
    copyBit.toBlankTM.Computes x [] ∧ copyBit.toBlankTM.RunsInTime x 1 :=
  copyBit.outputWithin_nil_eq_some_iff.1 (copyBit_output x [])

-- Ignoring the random tape changes the output on a random word that is not empty.
example (x : List Bool) (b : Bool) :
    copyBit.ignoreRandom.outputWithin x [b] 1 = some [] ∧
      copyBit.outputWithin x [b] 1 = some [b] :=
  ⟨(copyBit.outputWithin_ignoreRandom x [b] 1).trans (copyBit_output x []), copyBit_output x [b]⟩

-- Within one step only the first cell of the input and of the random word matter.
example {k s : ℕ} (M : RandomTapeTM k s) (a b : Bool) (x x' w w' : List Bool) :
    M.outputWithin (a :: x) (b :: w) 1 = M.outputWithin (a :: x') (b :: w') 1 :=
  M.outputWithin_congr (by simp) (by simp)

#print axioms primrec_outputWithin
#print axioms outputWithin_congr

end CSLibExtTest.RandomWord
