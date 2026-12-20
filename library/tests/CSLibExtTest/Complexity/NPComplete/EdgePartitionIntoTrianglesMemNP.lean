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
span a fourth triangle that no partition can use. The verifier accepts the list that gives each
edge its outer triangle and rejects a list that gives the edge `2 0` the inner triangle. It also
accepts an encoding that writes the vertex `2` of the edge `2 3` as `[false]`, which decodes to
`2` like the canonical code `[false, true]`; it rejects an edge list that repeats the edge `2 0`
in those two spellings, whose frames differ as bit strings; and it rejects every certificate for
the ring with the edge `2 0` also listed as `0 2`.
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

example : verifyWith checkRaw (bitEncode ring, bitEncode outer) = true ∧
    verifyWith checkRaw (bitEncode ring, bitEncode inner) = false := by
  simp only [verifyWith, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    checkRaw_eq (bitDecode_bitEncode ring) (bitDecode_bitEncode outer),
    checkRaw_eq (bitDecode_bitEncode ring) (bitDecode_bitEncode inner)]
  exact ⟨by decide, by decide⟩

-- The ring, with the vertex `2` of its edge `2 3` written as `[false]`.
private def ringRaw : List Bool :=
  delimit (encodeNat 6) ++ (bitEncode ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ)) ++
    delimit (delimit [false] ++ encodeNat 3) ++
      bitEncode ([(3, 4), (4, 2), (4, 5), (5, 0), (0, 4)] : List (ℕ × ℕ)))

example : ringRaw ≠ bitEncode ring ∧ verifyWith checkRaw (ringRaw, bitEncode outer) = true := by
  have hd : bitDecode (α := EdgePartitionIntoTrianglesInstance) ringRaw = some ring := by
    decide +kernel
  refine ⟨fun h => absurd (congrArg List.length h) (by decide +kernel), ?_⟩
  simp only [verifyWith, hd, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    checkRaw_eq hd (bitDecode_bitEncode outer)]
  decide

-- The edge `2 0` written with `[false, true]` and with `[false]` for `2`: the multiplicity check
-- on the raw frames passes, but the frames decode to the same edge.
private def twice : List Bool :=
  delimit (delimit [false, true] ++ encodeNat 0) ++ delimit (delimit [false] ++ encodeNat 0)

example : FrameCount.countCheck false twice [true, true] = true ∧ nodupRaw twice = false := by
  refine ⟨by decide +kernel, ?_⟩
  rw [nodupRaw_eq (es := [(2, 0), (2, 0)]) (by decide +kernel)]
  decide

-- So the verifier rejects the ring with its edge `2 0` repeated in that way, even with the outer
-- triangles of all its edges.
example : verifyWith checkRaw (delimit (encodeNat 6) ++
    (bitEncode ([(0, 1), (1, 2)] : List (ℕ × ℕ)) ++ twice ++
      bitEncode ([(2, 3), (3, 4), (4, 2), (4, 5), (5, 0), (0, 4)] : List (ℕ × ℕ))),
    bitEncode ((0, 1, 2) :: outer)) = false := by
  have hd : bitDecode (α := EdgePartitionIntoTrianglesInstance) (delimit (encodeNat 6) ++
      (bitEncode ([(0, 1), (1, 2)] : List (ℕ × ℕ)) ++ twice ++
        bitEncode ([(2, 3), (3, 4), (4, 2), (4, 5), (5, 0), (0, 4)] : List (ℕ × ℕ)))) =
      some (6, [(0, 1), (1, 2), (2, 0), (2, 0), (2, 3), (3, 4), (4, 2), (4, 5), (5, 0),
        (0, 4)]) := by
    decide +kernel
  simp only [verifyWith, hd, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    checkRaw_eq hd (bitDecode_bitEncode _)]
  decide

-- The ring with its edge `2 0` also listed as `0 2` is not well formed, so no certificate passes.
private abbrev ringBoth : EdgePartitionIntoTrianglesInstance :=
  (6, [(0, 1), (1, 2), (2, 0), (0, 2), (2, 3), (3, 4), (4, 2), (4, 5), (5, 0), (0, 4)])

example (w : List Bool) : verifyWith checkRaw (bitEncode ringBoth, w) = false := by
  cases hw : bitDecode (α := List (ℕ × ℕ × ℕ)) w with
  | none => simp [verifyWith, hw]
  | some C =>
    cases hv : verifyWith checkRaw (bitEncode ringBoth, w) with
    | false => rfl
    | true =>
      simp only [verifyWith, bitDecode_bitEncode, hw, Option.isSome_some, Bool.true_and,
        checkRaw_eq (bitDecode_bitEncode ringBoth) hw] at hv
      exact absurd (check_sound hv).1 (by unfold WellFormed; decide)

end CSLibExtTest.Complexity.NPComplete.EdgePartitionIntoTrianglesMemNP
