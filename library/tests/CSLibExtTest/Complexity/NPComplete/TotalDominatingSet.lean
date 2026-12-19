/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.TotalDominatingSet
import CSLibExt.Computability.Complexity.Karp.Clique

/-! # The SAT reduction and boundary cases of the VERTEX-COVER converter -/

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec totalDominatingSetDec :=
  satDec_polyManyOneRed_totalDominatingSet

-- Missing header, short and long adjacency lists, and a bound exceeding the vertex count.
example : convertGraph [] = [] := rfl
example : convertGraph (encodeKG 1 2 []) = [] := rfl
example : convertGraph (encodeKG 0 1 [true]) = [] := rfl
example : convertGraph (encodeKG 1 0 []) = [] := by
  rw [convert_valid _ _ _ (by decide)]; rfl

-- With no old vertices the two forced hubs dominate one another and their leaves.
example : convertGraph (encodeKG 0 0 []) =
    bitEncode ((4, [(0, 1), (0, 2), (1, 3)], 2) : TotalDominatingSetInstance) := by
  rw [convert_valid _ _ _ (by decide)]; rfl

-- One edge and one isolated old vertex: all three have spokes, but only the two endpoints
-- can dominate the new vertex 7.
example : convertGraph (encodeKG 1 3 [true, false, false]) = bitEncode
    ((8, [(0, 1), (0, 2), (1, 3), (0, 4), (0, 5), (0, 6), (4, 7), (6, 7)], 3) :
      TotalDominatingSetInstance) := by
  rw [convert_valid _ _ _ (by decide)]; rfl
