/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChromaticSumHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to CHROMATIC SUM: tests

The map gives every vertex `v` the three copies `3v`, `3v + 1` and `3v + 2`, adds one isolated
vertex, copies every edge into the three layers, puts a triangle on the copies of every vertex that
ends an edge, and takes as the bound the least sum of a proper coloring with positive colors.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChromaticSumHardness

open MetaMathlibExt.Complexity.NPComplete ChromaticSum
open Cslib.Complexity

-- The vertices that end an edge of the path `0 - 1 - 2`, each once.
example : active [(0, 1), (1, 2)] = [0, 1, 2] := by decide +kernel

-- One edge: its three layer copies and the triangles on the copies of its ends; the bound is
-- `1 + 2 + 3` for each end and `1` for the extra vertex.
example : toSum (2, [(0, 1)], 3) =
    (7, [(0, 3), (1, 4), (2, 5), (0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)], 13) := by
  decide +kernel

-- An isolated vertex gets no triangle: its three copies add `1 + 1 + 1` to the bound.
example : toSum (3, [(0, 1)], 3) =
    (10, [(0, 3), (1, 4), (2, 5), (0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)], 16) := by
  decide +kernel

-- SAT reduces to CHROMATIC SUM, so the problem is NP-hard.
example : NPHard chromaticSumDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_chromaticSum

end CSLibExtTest.Complexity.NPComplete.ChromaticSumHardness
