/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TwoOmissionPermutationWordOrderCertificates
public meta import CSLibExt.Computability.Automata.TwoOmissionPermutationWordOrderCertificates

import Mathlib.Tactic
open OmitOrder Equiv

private def action (i : Bool) : Perm (Fin 3) := if i then swap 0 1 else swap 1 2
example : pairRead action (fun i => if i then 1 else 0) false true ≠
    pairRead action (fun i => if i then 0 else 1) false true := by decide

/-- A three-slot word of transpositions on `Fin 3`, one slot per name. -/
private def word : List (Fin 3 × Perm (Fin 3)) := [(0, swap 0 1), (1, swap 1 2), (2, swap 0 2)]

-- Erasing one slot leaves the ordered product of the other two instructions, then the calibration.
example : output word (swap 1 2) (fun i => decide (i = 1)) = swap 0 1 * swap 0 2 * swap 1 2 := by
  decide
-- Erasing two slots leaves the remaining instruction, then the calibration.
example : output word (swap 1 2) (fun i => decide (i ≠ 1)) = swap 1 2 * swap 1 2 := by decide
-- With nothing erased, the output is the whole ordered product times the calibration.
example : output word 1 (fun _ => false) = swap 0 1 * swap 1 2 * swap 0 2 := by decide
