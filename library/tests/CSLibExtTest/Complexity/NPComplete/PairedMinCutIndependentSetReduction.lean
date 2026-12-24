/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PairedMinCutIndependentSetReduction

open Cslib.Complexity.Karp (encodeKG)
open CSLibExt.Complexity.NPComplete.PairedMinCut

-- Zero vertices with a zero target is accepted.
example : pairedMinCutDec (independentSetToPairedMinCut (encodeKG 0 0 [])) = true := by decide

-- A single edge admits one independent vertex but not two.
set_option maxRecDepth 2048 in
example : pairedMinCutDec (independentSetToPairedMinCut (encodeKG 1 2 [true])) = true := by decide

set_option maxRecDepth 2048 in
example : pairedMinCutDec (independentSetToPairedMinCut (encodeKG 2 2 [true])) = false := by decide

-- The edgeless two-vertex graph admits both vertices.
example : pairedMinCutDec (independentSetToPairedMinCut (encodeKG 2 2 [false])) = true := by decide

-- Wrong adjacency-bit counts, impossible cardinalities and undecodable inputs are rejected.
example : pairedMinCutDec (independentSetToPairedMinCut (encodeKG 0 2 [])) = false := by decide
example : pairedMinCutDec (independentSetToPairedMinCut (encodeKG 3 2 [false])) = false := by decide
example : pairedMinCutDec (independentSetToPairedMinCut [true]) = false := by decide

-- Public layout lemmas expose the target through the ordinary mathematical API.
example : independentSetToPairedMinCut (encodeKG 0 0 []) =
    MetaMathlibExt.BitstringEncoding.bitEncode ((1, [], 0) : Instance) := by
  simpa [Cslib.Complexity.Karp.pairs] using
    independentSetToPairedMinCut_valid 0 0 [] (by decide) (by decide)

example : independentSetToPairedMinCut (encodeKG 3 2 [false]) =
    MetaMathlibExt.BitstringEncoding.bitEncode
      ((1, [(((0, true), (0, false)), 1)], 0) : Instance) := by
  exact independentSetToPairedMinCut_invalid 3 2 [false] (by decide)

example : independentSetToPairedMinCut [true] =
    MetaMathlibExt.BitstringEncoding.bitEncode
      ((1, [(((0, true), (0, false)), 1)], 0) : Instance) := by
  exact independentSetToPairedMinCut_of_decode_none [true] (by decide)

example (x : List Bool) : Cslib.Complexity.Karp.indSetDec x =
    pairedMinCutDec (independentSetToPairedMinCut x) := independentSetDec_eq_pairedMinCutDec x
