/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThreeMemNP
meta import all CSLibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThreeMemNP
meta import MathlibExt.Computability.Complexity

/-! # BANDWIDTH for caterpillars with hairs of length at most 3: certificate tests -/

open MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree
open MetaMathlibExt.BitstringEncoding

example : bandwidthCaterpillarsHairLengthThreeDec ∈ Cslib.Complexity.NP :=
  bandwidthCaterpillarsHairLengthThree_mem_NP

-- The path `0 - 1 - 2 - 3` with body `0, 1, 2` and the hair `3`, in its natural order, has
-- bandwidth `1`.
example : check 4 1 [(0, 1), (1, 2), (2, 3)] [(0, 1), (1, 2), (2, 3)] [0, 1, 2, 3] [0, 1, 2]
    [(0, 0, 1, 0, 0, 0, 0), (1, 1, 2, 0, 0, 0, 0), (2, 2, 3, 0, 0, 0, 0),
      (3, 3, 4, 1, 2, 2, 2)] = true := by decide

-- The same certificate, run through the verifier on bit strings.
#guard verify (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 1) :
      MetaMathlibExt.Complexity.NPComplete.Bandwidth.BandwidthInstance),
    bitEncode (([(0, 1), (1, 2), (2, 3)], [0, 1, 2, 3], [0, 1, 2],
      [(0, 0, 1, 0, 0, 0, 0), (1, 1, 2, 0, 0, 0, 0), (2, 2, 3, 0, 0, 0, 0),
        (3, 3, 4, 1, 2, 2, 2)]) : Cert))

-- The bit-string verifier rejects the ordering `0, 2, 1, 3` of bandwidth `2`.
#guard !verify (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 1) :
      MetaMathlibExt.Complexity.NPComplete.Bandwidth.BandwidthInstance),
    bitEncode (([(0, 1), (1, 2), (2, 3)], [0, 2, 1, 3], [0, 1, 2],
      [(0, 0, 1, 0, 0, 0, 0), (1, 2, 3, 0, 0, 0, 0), (2, 1, 2, 0, 0, 0, 0),
        (3, 3, 4, 1, 2, 2, 2)]) : Cert))

-- The order `0, 2, 1, 3` puts the ends of the edge `(0, 1)` two apart.
example : check 4 1 [(0, 1), (1, 2), (2, 3)] [(0, 1), (1, 2), (2, 3)] [0, 2, 1, 3] [0, 1, 2]
    [(0, 0, 1, 0, 0, 0, 0), (1, 2, 3, 0, 0, 0, 0), (2, 1, 2, 0, 0, 0, 0),
      (3, 3, 4, 1, 2, 2, 2)] = false := by decide

-- A record whose position does not hold its vertex.
example : check 4 1 [(0, 1), (1, 2), (2, 3)] [(0, 1), (1, 2), (2, 3)] [0, 1, 2, 3] [0, 1, 2]
    [(0, 0, 1, 0, 0, 0, 0), (1, 1, 2, 0, 0, 0, 0), (2, 3, 4, 0, 0, 0, 0),
      (3, 3, 4, 1, 2, 2, 2)] = false := by decide

-- The body `0, 2, 1` is no path.
example : check 4 2 [(0, 1), (1, 2), (2, 3)] [(0, 1), (1, 2), (2, 3)] [0, 1, 2, 3] [0, 2, 1]
    [(0, 0, 2, 0, 0, 0, 0), (1, 1, 3, 0, 0, 0, 0), (2, 2, 4, 0, 0, 0, 0),
      (3, 3, 5, 1, 2, 2, 2)] = false := by decide

-- A depth-`0` record off the body.
example : check 4 1 [(0, 1), (1, 2), (2, 3)] [(0, 1), (1, 2), (2, 3)] [0, 1, 2, 3] [0, 1]
    [(0, 0, 1, 0, 0, 0, 0), (1, 1, 2, 0, 0, 0, 0), (2, 2, 3, 0, 0, 0, 0),
      (3, 3, 4, 1, 2, 2, 2)] = false := by decide

-- A hair vertex whose listed neighbours miss one of its edges.
example : check 4 1 [(0, 1), (1, 2), (2, 3)] [(0, 1), (1, 2), (2, 3)] [0, 1, 2, 3] [0, 1]
    [(0, 0, 1, 0, 0, 0, 0), (1, 1, 2, 0, 0, 0, 0), (2, 2, 3, 1, 1, 1, 1),
      (3, 3, 4, 2, 2, 2, 2)] = false := by decide

-- The path `0 - 1 - 2 - 3 - 4` with body `0`: the hair has length `4`.
example : check 5 1 [(0, 1), (1, 2), (2, 3), (3, 4)] [(0, 1), (1, 2), (2, 3), (3, 4)]
    [0, 1, 2, 3, 4] [0]
    [(0, 0, 1, 0, 0, 0, 0), (1, 1, 2, 1, 0, 0, 2), (2, 2, 3, 2, 1, 1, 3), (3, 3, 4, 3, 2, 2, 4),
      (4, 4, 5, 4, 3, 3, 3)] = false := by decide

-- An isolated vertex: four vertices but two edges, not a tree.
example : check 4 1 [(0, 1), (1, 2)] [(0, 1), (1, 2)] [0, 1, 2, 3] [0, 1, 2]
    [(0, 0, 1, 0, 0, 0, 0), (1, 1, 2, 0, 0, 0, 0), (2, 2, 3, 0, 0, 0, 0),
      (3, 3, 4, 0, 0, 0, 0)] = false := by decide

-- `K = 0` is malformed.
example : check 2 0 [(0, 1)] [(0, 1)] [0, 1] [0, 1]
    [(0, 0, 0, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0, 0)] = false := by decide

-- A bit string that is no certificate is rejected.
example : verify (bitEncode ((2, [(0, 1)], 1) :
    MetaMathlibExt.Complexity.NPComplete.Bandwidth.BandwidthInstance), [true]) = false := by
  decide

example : bandwidthCaterpillarsHairLengthThreeDec [] = false := by
  have h : bitDecode (α := MetaMathlibExt.Complexity.NPComplete.Bandwidth.BandwidthInstance) [] =
    none := rfl
  simp [bandwidthCaterpillarsHairLengthThreeDec, h]
