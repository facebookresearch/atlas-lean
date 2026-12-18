/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.SAT.MaxSAT.ClauseVote

open Cslib.Algorithms.SAT.MaxSAT Cslib.Algorithms.SAT.MaxSAT.Johnson
open Cslib.Algorithms.SAT.MaxSAT.ClauseVote

-- The votes ignore residual clause length. Johnson's conditional-expectation step does not.
private def different : Formula 3 :=
  [{(0, true)}, {(0, false), (1, true), (2, true)}, {(0, false), (1, true), (2, true)}]

#guard !(assignment different (List.finRange 3) 0)
#guard (step different (fun _ ↦ none) 0).1 0 = some true
#guard satCount different (assignment different (List.finRange 3)) = 2
#guard inspections different (List.finRange 3) = 15

-- On a tie the first bit is true. The second clause can also be satisfied with that bit false.
private def tight : Formula 2 := [{(0, false)}, {(0, true), (1, true)}]
#guard satCount tight (assignment tight (List.finRange 2)) = 1
#guard satCount tight (fun i ↦ decide (i = 1)) = 2
#guard satCount tight (assignment tight [1, 0]) = 2

example : tight.length ≤ 2 * satCount tight (assignment tight (List.finRange 2)) := by
  apply half _ _ (List.nodup_finRange _) List.mem_finRange
  decide
