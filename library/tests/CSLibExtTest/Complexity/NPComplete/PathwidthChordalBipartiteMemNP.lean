/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PathwidthChordalBipartiteMemNP

/-!
# Tests for the PATHWIDTH OF CHORDAL BIPARTITE GRAPHS verifier

The bipartite part of the verifier is that of `pathwidthBipartite_mem_NP`; these tests run the
record check `chordR` on raw edge lists and records and run `verify` with a stand-in bipartite
verifier.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite

open MetaMathlibExt.BitstringEncoding

-- The path `0 - 1 - 2 - 3` is induced in both directions. Each record lists only its start:
-- the inner vertices `1` and `2` are excluded.
private def path : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3)]

example : chordR (bitEncode path)
    (bitEncode ([((0, 1, 2, 3), [0]), ((3, 2, 1, 0), [3])] : List Rec)) = true := by
  decide +kernel

-- The reversed path has no record.
example : chordR (bitEncode path) (bitEncode ([((0, 1, 2, 3), [0])] : List Rec)) = false := by
  decide +kernel

-- A set that contains the end of the path.
example : chordR (bitEncode path)
    (bitEncode ([((0, 1, 2, 3), [0, 3]), ((3, 2, 1, 0), [3])] : List Rec)) = false := by
  decide +kernel

-- The cycle `0 - 1 - 2 - 3 - 4 - 5` has induced paths and no record.
example : chordR (bitEncode ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)] : List (ℕ × ℕ)))
    (bitEncode ([] : List Rec)) = false := by
  decide +kernel

-- On the cycle, a set closed under allowed neighbours from `0` reaches `3` through `5` and `4`.
example : chordR (bitEncode ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)] : List (ℕ × ℕ)))
    (bitEncode ([((0, 1, 2, 3), [0])] : List Rec)) = false := by
  decide +kernel

private abbrev Inst := PathwidthChordalGraphs.PathwidthChordalGraphsInstance

-- On `0 - 1 - 2 - 3` with `K = 1`, `verify` accepts when the bipartite verifier accepts and both
-- induced-path records are present.
example : verify (Polynomial.C 1000) (fun _ => true)
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 1) : Inst),
     delimit [] ++ bitEncode ([((0, 1, 2, 3), [0]), ((3, 2, 1, 0), [3])] : List Rec)) = true := by
  decide +kernel

-- On `0 - 1 - 2 - 3` with `K = 1`, `verify` rejects when the reversed record is missing.
example : verify (Polynomial.C 1000) (fun _ => true)
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 1) : Inst),
     delimit [] ++ bitEncode ([((0, 1, 2, 3), [0])] : List Rec)) = false := by
  decide +kernel

-- On `0 - 1 - 2 - 3` with `K = 1`, `verify` rejects when the bipartite verifier rejects.
example : verify (Polynomial.C 1000) (fun _ => false)
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 1) : Inst),
     delimit [] ++ bitEncode ([((0, 1, 2, 3), [0]), ((3, 2, 1, 0), [3])] : List Rec)) = false := by
  decide +kernel

example : pathwidthChordalBipartiteDec ∈ Cslib.Complexity.NP :=
  pathwidthChordalBipartite_mem_NP

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite
