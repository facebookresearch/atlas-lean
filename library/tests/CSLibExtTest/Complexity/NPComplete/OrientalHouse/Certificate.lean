/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Certificate

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Certificate

private def row (d : ℕ) : OrientalHouseInstance := ((0, 0), (0, 1), [[(0, 4), (1, d)]])

private def cert : Data := (1, 2, 2, [0, 1, 2], [(0, 0), (0, 1)])

-- The last clue can use the incoming step, but there is no outgoing step.
example : OrientalHouseFeasible (row 4) := by
  apply And.right (a := WellFormed (row 4))
  apply Certificate.sound (c := cert)
  simp [Accept, cert, Closed, BoardOK, row, PathOK, VisitOK, All, SomeAt, ink, point, Move]
  intros
  omega

example : ¬ Accept (row 3) cert := by
  simp [Accept, cert, Closed, BoardOK, row, PathOK, VisitOK, All, SomeAt, ink, point, Move]
