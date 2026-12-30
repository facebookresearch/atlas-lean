/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.TwoDimensionalBandwidthMemNP

/-!
# Tests of the sparse grid placement verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoDimensionalBandwidthMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Bandwidth (BandwidthInstance)
open MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth (verify)

private def check (i : BandwidthInstance) (rs : List (ℕ × ℕ × ℕ)) : Bool :=
  verify (bitEncode i, bitEncode rs)

-- Only the endpoints need records. A repeated vertex may have identical records.
example : check (10, [(1, 0)], 2) [(0, 1, 0), (1, 0, 1), (1, 0, 1)] = true := by decide
example : check (5, [], 0) [] = true := by decide

-- The sum, not the maximum, of the coordinate differences matters.
example : check (2, [(0, 1)], 1) [(0, 0, 0), (1, 1, 1)] = false := by decide
example : check (2, [(0, 1)], 1) [(0, 1, 0), (1, 0, 1)] = false := by decide

-- A collision, including one between nonadjacent vertices, two positions for the same vertex,
-- or a missing endpoint.
example : check (2, [(0, 1)], 1) [(0, 0, 0), (1, 0, 0)] = false := by decide
example : check (3, [(0, 1), (1, 2)], 1) [(0, 0, 0), (1, 1, 0), (2, 0, 0)] = false := by
  decide
example : check (2, [(0, 1)], 1) [(0, 0, 0), (1, 1, 0), (0, 1, 1)] = false := by decide
example : check (2, [(0, 1)], 1) [(0, 0, 0)] = false := by decide

-- Malformed edge list, undecodable input and undecodable certificate.
example : check (2, [(0, 1), (1, 0)], 1) [(0, 0, 0), (1, 1, 0)] = false := by decide
example : verify ([], []) = false := by decide
example : verify (bitEncode ((1, [], 0) : BandwidthInstance), [true]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.TwoDimensionalBandwidthMemNP
