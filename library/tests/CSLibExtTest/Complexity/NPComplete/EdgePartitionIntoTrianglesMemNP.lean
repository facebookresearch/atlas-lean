/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesMemNP

/-!
# EDGE PARTITION INTO TRIANGLES belongs to NP: tests

A ring of three triangles `0 1 2`, `2 3 4` and `4 5 0`, whose gluing vertices `0`, `2` and `4`
span a fourth triangle that no partition can use. The check accepts the list that gives each edge
its outer triangle, and the list of the three outer triangles alone. It rejects a list that gives
the edge `2 0` the inner triangle, a list without a triangle for the edge `4 5`, the outer
triangles for the ring with its edge `2 0` repeated, and every list for the ring with the edge
`2 0` also listed as `0 2`.

The decision problem accepts an encoding of the ring that writes the vertex `2` of the edge `2 3`
as `[false]`, which decodes to `2` like the canonical code `[false, true]`; it rejects an edge
list that repeats the edge `2 0` in those two spellings, whose frames differ as bit strings.
-/

namespace CSLibExtTest.Complexity.NPComplete.EdgePartitionIntoTrianglesMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles
open Cslib.Complexity.PolynomialEncoding

-- The ring: three triangles glued at the vertices `0`, `2` and `4`.
private abbrev ring : EdgePartitionIntoTrianglesInstance :=
  (6, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2), (4, 5), (5, 0), (0, 4)])

-- Each edge with the outer triangle that contains it, in the order of the edges.
private abbrev outer : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (1, 2, 0), (2, 0, 1), (2, 3, 4), (3, 4, 2), (4, 2, 3), (4, 5, 0), (5, 0, 4),
    (0, 4, 5)]

-- The same, except that the edge `2 0` gets the inner triangle `0 2 4`, which shares the edge
-- `0 2` with the triangle `0 1 2` of the edge `0 1` without being that triangle.
private abbrev inner : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (1, 2, 0), (0, 2, 4), (2, 3, 4), (3, 4, 2), (4, 2, 3), (4, 5, 0), (5, 0, 4),
    (0, 4, 5)]

example : check ring outer = true ∧ check ring inner = false := ⟨by decide, by decide⟩

-- The three outer triangles, each listed once, pass; without the last one the edge `4 5` has none.
example : check ring [(0, 1, 2), (2, 3, 4), (4, 5, 0)] = true ∧
    check ring [(0, 1, 2), (2, 3, 4)] = false := ⟨by decide, by decide⟩

-- The ring, with the vertex `2` of its edge `2 3` written as `[false]`.
private def ringRaw : List Bool :=
  delimit (encodeNat 6) ++ (bitEncode ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ)) ++
    delimit (delimit [false] ++ encodeNat 3) ++
      bitEncode ([(3, 4), (4, 2), (4, 5), (5, 0), (0, 4)] : List (ℕ × ℕ)))

example : ringRaw ≠ bitEncode ring ∧ edgePartitionIntoTrianglesDec ringRaw = true := by
  have hd : bitDecode (α := EdgePartitionIntoTrianglesInstance) ringRaw = some ring := by
    decide +kernel
  refine ⟨fun h => absurd (congrArg List.length h) (by decide +kernel), ?_⟩
  simp only [edgePartitionIntoTrianglesDec, hd, decide_eq_true_eq]
  exact check_sound (C := outer) (by decide)

-- The edge `2 0` written with `[false, true]` and with `[false]` for `2`: two different frames that
-- decode to the same edge.
private def twice : List Bool :=
  delimit (delimit [false, true] ++ encodeNat 0) ++ delimit (delimit [false] ++ encodeNat 0)

-- The ring with its edge `2 0` repeated.
private abbrev ringTwice : EdgePartitionIntoTrianglesInstance :=
  (6, [(0, 1), (1, 2), (2, 0), (2, 0), (2, 3), (3, 4), (4, 2), (4, 5), (5, 0), (0, 4)])

example : check ringTwice ((0, 1, 2) :: outer) = false := by decide

-- So the decision problem rejects the ring with its edge `2 0` repeated in those two spellings.
example : edgePartitionIntoTrianglesDec (delimit (encodeNat 6) ++
    (bitEncode ([(0, 1), (1, 2)] : List (ℕ × ℕ)) ++ twice ++
      bitEncode ([(2, 3), (3, 4), (4, 2), (4, 5), (5, 0), (0, 4)] : List (ℕ × ℕ)))) = false := by
  have hd : bitDecode (α := EdgePartitionIntoTrianglesInstance) (delimit (encodeNat 6) ++
      (bitEncode ([(0, 1), (1, 2)] : List (ℕ × ℕ)) ++ twice ++
        bitEncode ([(2, 3), (3, 4), (4, 2), (4, 5), (5, 0), (0, 4)] : List (ℕ × ℕ)))) =
      some ringTwice := by
    decide +kernel
  simp only [edgePartitionIntoTrianglesDec, hd, decide_eq_false_iff_not]
  exact fun h => absurd h.1.1 (by decide)

-- The ring with its edge `2 0` also listed as `0 2` is not well formed, so no list passes.
private abbrev ringBoth : EdgePartitionIntoTrianglesInstance :=
  (6, [(0, 1), (1, 2), (2, 0), (0, 2), (2, 3), (3, 4), (4, 2), (4, 5), (5, 0), (0, 4)])

example (C : List (ℕ × ℕ × ℕ)) : check ringBoth C = false := by
  cases hv : check ringBoth C with
  | false => rfl
  | true => exact absurd (check_sound hv).1 (by unfold WellFormed; decide)

end CSLibExtTest.Complexity.NPComplete.EdgePartitionIntoTrianglesMemNP
