/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.IndependentSetLocallyConnectedSatDecPolyManyOneRedIndependentSetLocallyConnected

/-! # SAT reduction and boundary cases of the double-cone construction -/

open Cslib.Complexity.Karp (encodeKG)
open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected
open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet
  (TriangleFreeIndependentSetInstance)

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec independentSetLocallyConnectedDec :=
  satDec_polyManyOneRed_independentSetLocallyConnected

-- The two original vertices stay nonadjacent, and both new vertices see each other.
example : convertGraph (encodeKG 2 2 [false]) = bitEncode
    ((4, [(0, 3), (1, 3), (2, 3), (0, 2), (1, 2)], 2) : TriangleFreeIndependentSetInstance) := by
  decide

-- An existing edge is preserved as well, giving the complete graph on four vertices.
example : convertGraph (encodeKG 2 2 [true]) = bitEncode
    ((4, [(0, 3), (1, 3), (2, 3), (0, 2), (1, 2), (0, 1)], 2) :
      TriangleFreeIndependentSetInstance) := by decide

-- Even the empty graph has an independent set of size zero, but not of size one.
example : convertGraph (encodeKG 0 0 []) =
    bitEncode ((2, [(0, 1)], 1) : TriangleFreeIndependentSetInstance) := by decide
example : convertGraph (encodeKG 1 0 []) = [] := by decide

-- Neither a missing header nor missing pair bits may pass the zero-bound test.
example : convertGraph [] = [] := by decide
example : convertGraph (encodeKG 0 2 []) = [] := by decide
