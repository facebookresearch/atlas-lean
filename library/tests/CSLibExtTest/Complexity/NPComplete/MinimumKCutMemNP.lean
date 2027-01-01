/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MinimumKCutMemNP

/-!
# MINIMUM k-CUT belongs to NP: tests

The first example restates `minimumKCut_mem_NP`. Instances: the triangle `0, 1, 2` with edge weights
`2`, `5`, `1`, three parts, and five or four vertices. With five vertices and the bound `0`, `check`
accepts the certificate that puts the triangle in the part `0`; it rejects it with four vertices.
With five vertices, it also rejects a certificate that lists a vertex with two parts, and one with
the part `3`. With the vertex `2` alone in the part `1`, it accepts the bound `6`, the weight of the
cut edges, and rejects the bound `5`. An edge with an unlisted end counts as cut. The last examples
reject a repeated edge, a repeated edge in the other orientation, a loop and a single part.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumKCutMemNP

open MetaMathlibExt.Complexity.NPComplete.MinimumKCut

-- The theorem, in the form stated for the problem.
example : minimumKCutDec ∈ Cslib.Complexity.NP :=
  minimumKCut_mem_NP

-- The triangle `0, 1, 2` with weights `2`, `5` and `1`, on `n` vertices, three parts, bound `B`.
private abbrev triangle (n B : ℕ) : MinimumKCutInstance :=
  (n, [(0, 1, 2), (1, 2, 5), (2, 0, 1)], 3, B)

-- The whole triangle in the part `0`.
private abbrev oneBlock : List (ℕ × ℕ) := [(0, 0), (1, 0), (2, 0)]

-- Five vertices: the isolated vertices `3` and `4` fill the parts `1` and `2`, since
-- `3 + 3 ≤ 5 + 1`. No edge is cut.
example : check (triangle 5 0) oneBlock = true := by
  decide

-- Four vertices: one isolated vertex cannot fill two empty parts, since `3 + 3 > 4 + 1`.
example : check (triangle 4 0) oneBlock = false := by
  decide

-- The vertex `2` is listed with the parts `0` and `1`; only the test for distinct vertices fails.
example : check (triangle 5 0) [(0, 0), (1, 0), (2, 0), (2, 1)] = false := by
  decide

-- The parts are `0`, `1` and `2`; only the test for the part `3` fails.
example : check (triangle 5 6) [(0, 0), (1, 0), (2, 3)] = false := by
  decide

-- The vertex `2` alone in the part `1` cuts the edges of weights `5` and `1`: it passes with the
-- bound `6`, not with the bound `5`.
example : check (triangle 5 6) [(0, 0), (1, 0), (2, 1)] = true := by
  decide

example : check (triangle 5 5) [(0, 0), (1, 0), (2, 1)] = false := by
  decide

-- The edges at the unlisted vertex `2` count as cut.
example : check (triangle 5 6) [(0, 0), (1, 0)] = true := by
  decide

example : check (triangle 5 5) [(0, 0), (1, 0)] = false := by
  decide

-- Malformed instances: a repeated edge, in the same and in the other orientation, a loop, and
-- `k = 1`.
example : check (5, [(0, 1, 2), (0, 1, 3)], 3, 9) [(0, 0), (1, 0)] = false := by
  decide

example : check (5, [(0, 1, 2), (1, 0, 3)], 3, 9) [(0, 0), (1, 0)] = false := by
  decide

example : check (5, [(0, 0, 2)], 3, 9) [(0, 0)] = false := by
  decide

example : check (5, [(0, 1, 2)], 1, 9) [(0, 0), (1, 0)] = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.MinimumKCutMemNP
