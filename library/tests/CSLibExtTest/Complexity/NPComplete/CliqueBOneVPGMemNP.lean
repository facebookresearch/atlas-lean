/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueBOneVPGMemNP

/-! # Tests of the one-bend grid clique certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG

example : cliqueBOneVPGDec ∈ Cslib.Complexity.NP := cliqueBOneVPG_mem_NP

-- A large edgeless graph needs no path rows, even for the size-one clique.
example : accept (2 ^ 80, [], 1) ([], [0], [], []) := by
  simp [accept, List.pairwise_cons]

-- Two paths whose interiors meet. The point (0,1) distinguishes them.
def horizontal : BendPath := ((0, 1), (2, 1), (2, 1))
def vertical : BendPath := ((1, 0), (1, 0), (1, 2))

def crossing : Cert := ([(1, 0)], [0, 1], [(0, horizontal), (1, vertical)], [(0, 1)])

example : accept (3, [(1, 0)], 2) crossing := by
  simp [accept, crossing, before, Prod.Lex.lt_iff, List.pairwise_cons, linked, seen,
    separated, horizontal, vertical, IsBendPath, hit, crosses, overlap, pathPoints, legPoints]

-- Repetition in the input cannot be certified by repeating the edge in the sorted copy.
example : ¬accept (3, [(1, 0), (1, 0)], 2) ([(1, 0), (1, 0)], crossing.2) := by
  simp [accept, List.pairwise_cons, before]

-- Different triples can trace the same point set, even in opposite directions.
example (ps : List Point) : ¬separated ps horizontal ((2, 1), (0, 1), (0, 1)) := by
  simp [separated, horizontal, pathPoints, legPoints]
  grind

end MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG
