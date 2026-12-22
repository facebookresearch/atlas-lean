/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GraphHomomorphismMemNP

/-!
# GRAPH HOMOMORPHISM belongs to NP: tests

The instance `starToEdge` asks for a homomorphism from the star with centre `3` and leaves `0`, `1`
and `2` to the graph on three vertices whose only edge joins `2` and `0`. Sending the centre to `2`
and the leaves to `0` is one: the check and the verifier accept its images, listed edge by edge, and
accept them again when the image `2` is written in its shorter binary form. Images that give the
centre two values, or a leaf the value of the centre, are rejected. The same images are rejected on
three malformed variants of the instance, which the GRAPH COLORING check catches: the target lists
its edge in both orientations, a source pair has an endpoint out of range, and the source lists one
edge in both orientations. One source vertex and no target vertex admit no map. A bit string that
decodes to no instance is rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphHomomorphismMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism

-- Star with centre `3` and leaves `0`, `1`, `2`; target: three vertices, one edge `(2, 0)`.
private abbrev starToEdge : GraphHomomorphismInstance := (4, [(0, 3), (3, 1), (2, 3)], 3, [(2, 0)])

-- Its images `3 ↦ 2` and `0, 1, 2 ↦ 0`, one pair per source edge. The pairs `(0, 2)` meet the
-- target edge reversed.
private abbrev starImages : List (ℕ × ℕ) := [(0, 2), (2, 0), (0, 2)]

example : check starToEdge starImages = true := by
  decide

example : verify (bitEncode starToEdge, bitEncode starImages) = true := by
  decide

-- The first pair sends the centre to `2` and the second to `0`.
example : check starToEdge [(0, 2), (0, 2), (0, 2)] = false := by
  decide

example : verify (bitEncode starToEdge, bitEncode ([(0, 2), (0, 2), (0, 2)] : List (ℕ × ℕ))) =
    false := by
  decide

-- The leaf `1` and the centre both go to `2`, and no target edge is a loop.
example : check starToEdge [(0, 2), (2, 2), (0, 2)] = false := by
  decide

-- Each image `2` below is spelled `[false]` rather than `[false, true]`. Both spellings decode to
-- `2`, so this bit string decodes to `starImages`, and the verifier accepts it.
private abbrev starImagesShort : List Bool :=
  delimit (delimit [] ++ [false]) ++ delimit (delimit [false] ++ []) ++
    delimit (delimit [] ++ [false])

example : bitDecode (α := List (ℕ × ℕ)) starImagesShort = some starImages := by
  decide

example : verify (bitEncode starToEdge, starImagesShort) = true := by
  decide

-- The target lists its edge as `(2, 0)` and as `(0, 2)`: malformed, so the images fail.
example : verify (bitEncode ((4, [(0, 3), (3, 1), (2, 3)], 3, [(2, 0), (0, 2)]) :
    GraphHomomorphismInstance), bitEncode starImages) = false := by
  decide

-- The third source pair `(2, 6)` has the endpoint `6`, not below `4`: malformed.
example : verify (bitEncode ((4, [(0, 3), (3, 1), (2, 6)], 3, [(2, 0)]) :
    GraphHomomorphismInstance), bitEncode starImages) = false := by
  decide

-- The source lists the edge between `0` and `3` as `(0, 3)` and as `(3, 0)`: malformed.
example : verify (bitEncode ((4, [(0, 3), (3, 1), (3, 0)], 3, [(2, 0)]) :
    GraphHomomorphismInstance), bitEncode ([(0, 2), (2, 0), (2, 0)] : List (ℕ × ℕ))) = false := by
  decide

-- One source vertex and no target vertex: no map exists, and the empty list of images fails.
example : verify (bitEncode ((1, [], 0, []) : GraphHomomorphismInstance),
    bitEncode ([] : List (ℕ × ℕ))) = false := by
  decide

-- `[false]` closes the frame of `n` and leaves nothing to decode `E`, `m` and `F` from: it is no
-- instance, and it fails.
example : verify ([false], []) = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.GraphHomomorphismMemNP
