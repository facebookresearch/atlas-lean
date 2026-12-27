/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CorralMemNP
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP

/-!
# Tests for the NP verifier of CORRAL (BAG)

The verifier runs on encoded grids and certificates.

1. The `1 × 1` grid with the number `1`, with the loop around its square: accepted; with the number
   `2`, one more than the squares the numbered square sees: rejected.
2. The `2 × 2` grid with the number `3` in its last square, with the loop around the whole grid:
   accepted; with the number `4`: rejected.
3. A structurally invalid certificate, the corner points of the `1 × 1` loop in an order with
   diagonal steps and the records unchanged: rejected.
4. Malformed inputs: a certificate that does not decode, an empty grid and a ragged grid: rejected.
-/

open MetaMathlibExt.Complexity.NPComplete.Corral MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BanksWinner (nodupRaw_pair)

namespace CSLibExtTest.Complexity.NPComplete.CorralMemNP

-- 1. The `1 × 1` grid: the loop around its square, and the record of the square.
-- The distinctness test of the cycle's points is read through `BanksWinner.nodupRaw_pair`.
example : verify (bitEncode ([[1]] : CorralInstance),
    bitEncode ((((1, 1), [(0, 0), (0, 1), (1, 1), (1, 0)], [[(0, 0, true, 0, 0, 0, 0)]])) :
      Cert)) = true := by
  rw [verify, checkR, cycleOkR,
    nodupRaw_pair (L := [(0, 0), (0, 1), (1, 1), (1, 0)]) (by decide +kernel)]
  decide +kernel

example : verify (bitEncode ([[2]] : CorralInstance),
    bitEncode ((((1, 1), [(0, 0), (0, 1), (1, 1), (1, 0)], [[(0, 0, true, 0, 0, 0, 0)]])) :
      Cert)) = false := by
  rw [verify, checkR, cycleOkR,
    nodupRaw_pair (L := [(0, 0), (0, 1), (1, 1), (1, 0)]) (by decide +kernel)]
  decide +kernel

-- 2. The `2 × 2` grid with the number `3` in its last square: the loop around the whole grid, and
-- the records of the four squares, all inside, with runs over the whole row and column.
example : verify (bitEncode ([[0, 0], [0, 3]] : CorralInstance),
    bitEncode ((((2, 2), [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (1, 0)],
      [[(0, 0, true, 0, 1, 0, 1), (0, 1, true, 0, 1, 0, 1)],
        [(1, 0, true, 0, 1, 0, 1), (1, 1, true, 0, 1, 0, 1)]])) : Cert)) = true := by
  rw [verify, checkR, cycleOkR, nodupRaw_pair
    (L := [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (1, 0)]) (by decide +kernel)]
  decide +kernel

example : verify (bitEncode ([[0, 0], [0, 4]] : CorralInstance),
    bitEncode ((((2, 2), [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (1, 0)],
      [[(0, 0, true, 0, 1, 0, 1), (0, 1, true, 0, 1, 0, 1)],
        [(1, 0, true, 0, 1, 0, 1), (1, 1, true, 0, 1, 0, 1)]])) : Cert)) = false := by
  rw [verify, checkR, cycleOkR, nodupRaw_pair
    (L := [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (1, 0)]) (by decide +kernel)]
  decide +kernel

-- 3. The corner points of the `1 × 1` loop in an order with diagonal steps.
example : verify (bitEncode ([[1]] : CorralInstance),
    bitEncode ((((1, 1), [(0, 0), (1, 1), (0, 1), (1, 0)], [[(0, 0, true, 0, 0, 0, 0)]])) :
      Cert)) = false := by
  rw [verify, checkR, cycleOkR,
    nodupRaw_pair (L := [(0, 0), (1, 1), (0, 1), (1, 0)]) (by decide +kernel)]
  decide +kernel

-- 4. A certificate that does not decode, an empty grid and a ragged grid.
example : verify (bitEncode ([[1]] : CorralInstance), [true]) = false := by
  decide +kernel

example : verify (bitEncode ([] : CorralInstance),
    bitEncode ((((1, 1), [(0, 0), (0, 1), (1, 1), (1, 0)], [[(0, 0, true, 0, 0, 0, 0)]])) :
      Cert)) = false := by
  decide +kernel

example : verify (bitEncode ([[1], []] : CorralInstance),
    bitEncode ((((2, 1), [(0, 0), (0, 1), (1, 1), (1, 0)], [[(0, 0, true, 0, 0, 0, 0)]])) :
      Cert)) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.CorralMemNP
