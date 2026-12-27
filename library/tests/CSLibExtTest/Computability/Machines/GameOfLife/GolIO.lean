/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Computability.Machines.GameOfLife.IOExecution
#check Cslib.Computability.GameOfLife.ioStep_deterministic
#print axioms Cslib.Computability.GameOfLife.ioStep_deterministic
#print axioms Cslib.Computability.GameOfLife.ioSteps_deterministic
#print axioms Cslib.Computability.GameOfLife.ioStep_clear_iff
#print axioms Cslib.Computability.GameOfLife.ioSteps_clear_eq_iterate
#print axioms Cslib.Computability.GameOfLife.ioSteps_add


open Cslib.Computability.GameOfLife

-- An empty configuration satisfies the cleared interface without port replacement.
example (m : Modifier) (h : m.assertContent = ∅) : ioStep m.clear ∅ ∅ := by
  apply (ioStep_clear_iff m ∅ ∅).mpr
  simp [h]
