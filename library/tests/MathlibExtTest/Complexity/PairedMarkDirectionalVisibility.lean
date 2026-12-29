/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairedMarkDirectionalVisibility
import Mathlib.Tactic

-- Ticket pairs have actual gap lengths, not prefix indices. Enumerate every possible
-- pair of marked tick positions and compare its count with that of its reverse.
private def tickets := [(4,2),(4,2),(2,3),(2,3),(3,1),(3,1),(1,4),(1,4)]
private def stamped := tickets.flatMap fun (x,y) =>
  (List.range x).flatMap fun a => (List.range y).map fun b => (a,b)
private def balance (t : List (ℕ × ℕ)) (i j : ℕ) :=
  ((t.count (i,j):ℤ)-(t.count (j,i):ℤ)).natAbs
private def discrepancy (t : List (ℕ × ℕ)) :=
  ((List.range 5).map fun i => ((List.range 5).map fun j => balance t i j).sum).sum

example : discrepancy tickets=16 ∧ discrepancy stamped=4 ∧ balance stamped 3 1=2 := by decide
