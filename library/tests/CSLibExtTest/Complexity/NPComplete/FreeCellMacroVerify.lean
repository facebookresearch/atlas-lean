/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FreeCellMacroVerify

/-!
# Tests for the checker of FreeCell macro plans

The record checker accepts a table with one record of the cell rule and a table that splits a run
at a station. It rejects a record that cites itself or a later record, and a record of the cell
rule whose run does not fit in the vacant cells. The step checker accepts one certified transfer
between two small states and rejects the same record when the tableau is too narrow. The plan
checker accepts a plan of a small solvable task and rejects the same plan stopped one move early.
-/

namespace CSLibExtTest.Complexity.NPComplete.FreeCellMacroVerify

open MetaMathlibExt.Complexity.NPComplete.FreeCell
open MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

/-- A black three with a red two on it. -/
private abbrev run : List Card := [(2, 3), (0, 2)]

/-- No scratch piles and no cell cards. -/
private abbrev bare : State := ([], [])

/-- The cell rule with one vacant cell: the red two waits there while the three moves. -/
private abbrev cellRec : MNode := ((run, bare, 0, 1), (0, 0, 0, 0, 0, bare))

example : nodesB [cellRec] = true := by decide +kernel

/-- The run split at its second card around an unused station: each part moves alone, with no
vacant cell. The split record cites the two earlier records. -/
private abbrev splitTable : List MNode :=
  [(([(2, 3)], bare, 0, 0), (0, 0, 0, 0, 0, bare)),
    (([(0, 2)], bare, 0, 0), (0, 0, 0, 0, 0, bare)),
    ((run, bare, 1, 0), (3, 0, 1, 0, 1, bare))]

example : nodesB splitTable = true := by decide +kernel

/-- The same split with the split record first: it cites records that come after it. -/
example : nodesB [((run, bare, 1, 0), (3, 1, 2, 0, 1, bare)),
    (([(2, 3)], bare, 0, 0), (0, 0, 0, 0, 0, bare)),
    (([(0, 2)], bare, 0, 0), (0, 0, 0, 0, 0, bare))] = false := by decide +kernel

/-- A scratch pile of one card moved to a new position gives the same state, so a record of the
scratch-move rule could justify itself; it is rejected because it cites its own position. -/
example : nodesB [((run, ([[(3, 9)]], []), 1, 0), (1, 0, 0, 0, 0, ([[(3, 9)]], [])))] = false := by
  decide +kernel

/-- The cell rule with no vacant cell for the red two. -/
example : nodesB [((run, bare, 0, 0), (0, 0, 0, 0, 0, bare))] = false := by decide +kernel

/-- The cell rule with its one cell already holding a card. -/
example : nodesB [((run, ([], [(1, 9)]), 0, 1), (0, 0, 0, 0, 0, bare))] = false := by
  decide +kernel

/-- The run moves from one red four onto the other, through one vacant cell. -/
private abbrev transfer : MStep := (1, [cellRec], 0, [(1, 4)], [(0, 4)], [])

/-- The run on the four of hearts, the four of diamonds alone. -/
private abbrev before : State := ([[(1, 4), (2, 3), (0, 2)], [(0, 4)]], [])

/-- The run on the four of diamonds. -/
private abbrev after : State := ([[(1, 4)], [(0, 4), (2, 3), (0, 2)]], [])

/-- Two tableau positions and one free cell suffice. -/
example : stepB (4, 2, 1, []) before after transfer = true := by decide +kernel

/-- With one tableau position the two bases do not fit. -/
example : stepB (4, 1, 1, []) before after transfer = false := by decide +kernel

/-- The `1`-deck in one pile, one tableau position and no free cell. -/
private abbrev small : FreeCellInstance := (1, 1, 0, [[(0, 1), (1, 1), (2, 1), (3, 1)]])

/-- Its plan: the top card goes to the foundation four times. -/
private abbrev plan : List State :=
  [([[(0, 1), (1, 1), (2, 1), (3, 1)]], []), ([[(0, 1), (1, 1), (2, 1)]], []),
    ([[(0, 1), (1, 1)]], []), ([[(0, 1)]], []), ([], [])]

example : macroPlanB small (plan, List.replicate 4 moveStep) = true := by decide +kernel

/-- The same plan stopped before its last move ends with a card in play. -/
example : macroPlanB small (plan.dropLast, List.replicate 3 moveStep) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.FreeCellMacroVerify
