/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.GraphHomomorphismIdentificationMemNP

/-!
# GRAPH HOMOMORPHISM (identification of nonadjacent vertices) belongs to NP: tests

The theorem in the form stated for the problem; the check on a 4-cycle with an isolated vertex
folded onto an edge with an isolated vertex, which passes with its certificate, on the decoded
data and on the encodings, and fails when the images identify the endpoints of an edge, when the
star repeats a vertex and when the count of isolated vertices is wrong; an instance with `2 ^ 64`
vertices whose short certificate passes; an edge that cannot cover an edge and an isolated
vertex; a vertex with no vertex to go to; and an instance whose vertex count is written with a
noncanonical code.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphHomomorphismIdentificationMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismIdentification

-- The theorem, in the form stated for the problem.
example : graphHomomorphismIdentificationDec ∈ Cslib.Complexity.NP :=
  graphHomomorphismIdentification_mem_NP

-- The 4-cycle `0 - 1 - 2 - 3 - 0` with the isolated vertex `4`, and the edge `0 - 1` with the
-- isolated vertex `2`: identifying `0` with `2` and `1` with `3` folds the cycle onto the edge,
-- and the isolated vertex `4` goes to the isolated vertex `2`.
private abbrev squareFold : GraphHomomorphismIdentificationInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 0)], 3, [(0, 1)])

-- The images of the endpoints of the four edges, the star joining the two endpoints of `H` to
-- the vertex `3`, the four endpoints of `G`, one isolated vertex of `H`, and slack `0`.
private abbrev squareCert : Witness :=
  ([(0, 1), (1, 0), (0, 1), (1, 0)], [(0, 3), (1, 3)], [0, 1, 2, 3], 4, 1, 0)

example : check squareFold squareCert = true ∧
    checkRaw (bitEncode squareFold) (bitEncode squareCert) = true := by
  have h : check squareFold squareCert = true := by decide
  exact ⟨h, (checkRaw_eq (bitDecode_bitEncode squareFold) (bitDecode_bitEncode squareCert)).trans h⟩

-- So the problem accepts the instance.
example : graphHomomorphismIdentificationDec (bitEncode squareFold) = true := by
  simpa [graphHomomorphismIdentificationDec, bitDecode_bitEncode] using
    check_sound (i := squareFold) (c := squareCert) (by decide)

-- Images that identify the endpoints of the edges `0 - 1` and `1 - 2` fail, and so do a star
-- that repeats the vertex `0` and a count of two isolated vertices of `H`.
example : check squareFold
    ([(0, 0), (0, 0), (0, 1), (1, 0)], [(0, 3), (1, 3)], [0, 1, 2, 3], 4, 1, 0) = false := by
  decide

example : check squareFold
    ([(0, 1), (1, 0), (0, 1), (1, 0)], [(0, 3), (0, 3)], [0, 1, 2, 3], 4, 1, 0) = false := by
  decide

example : check squareFold
    ([(0, 1), (1, 0), (0, 1), (1, 0)], [(0, 3), (1, 3)], [0, 1, 2, 3], 4, 2, 0) = false := by
  decide

-- An edge with `2 ^ 64 - 2` isolated vertices folds onto an edge with `2 ^ 64 - 3` isolated
-- vertices. The certificate lists no isolated vertex: it has one color pair, a star with two
-- edges and two listed vertices.
private abbrev hugeFold : GraphHomomorphismIdentificationInstance :=
  (2 ^ 64, [(0, 1)], 2 ^ 64 - 1, [(0, 1)])

private abbrev hugeCert : Witness :=
  ([(0, 1)], [(0, 2 ^ 64 - 1), (1, 2 ^ 64 - 1)], [0, 1], 2 ^ 64, 2 ^ 64 - 3, 1)

example : check hugeFold hugeCert = true := by
  decide

example : graphHomomorphismIdentificationDec (bitEncode hugeFold) = true := by
  simpa [graphHomomorphismIdentificationDec, bitDecode_bitEncode] using
    check_sound (i := hugeFold) (c := hugeCert) (by decide)

-- An edge cannot be folded onto an edge with an isolated vertex: no map from two vertices onto
-- three. The count of isolated vertices then fails the sum.
private abbrev tooFew : GraphHomomorphismIdentificationInstance := (2, [(0, 1)], 3, [(0, 1)])

example : graphHomomorphismIdentificationDec (bitEncode tooFew) = false := by
  have h : ¬ GraphHomomorphismIdentificationFeasible tooFew := by
    rintro ⟨f, hf, -, -⟩
    have := Fintype.card_le_of_surjective f hf
    simp at this
  simp [graphHomomorphismIdentificationDec, bitDecode_bitEncode, h]

example : check tooFew ([(0, 1)], [(0, 3), (1, 3)], [0, 1], 4, 1, 0) = false := by
  decide

-- With no vertex in `H`, `G` must have none: for one vertex and no edges the counts add up, but
-- the GRAPH COLORING check rejects a vertex with no color.
example : check (1, [], 0, []) ([], [], [], 0, 0, 1) = false := by
  decide

-- The 4-cycle folded onto an edge, with `n₂ = 2` written as `[false]`, a code that decodes to
-- `2` but is not the canonical code `[false, true]`. The raw check normalizes the vertex counts
-- before the sums, so the certificate passes.
private def rawSquare : List Bool :=
  delimit (encodeNat 4) ++ (delimit (bitEncode ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (ℕ × ℕ))) ++
    (delimit [false] ++ bitEncode ([(0, 1)] : List (ℕ × ℕ))))

example : checkRaw rawSquare (bitEncode (([(0, 1), (1, 0), (0, 1), (1, 0)], [(0, 2), (1, 2)],
    [0, 1, 2, 3], 3, 0, 0) : Witness)) = true := by
  have hx : bitDecode (α := GraphHomomorphismIdentificationInstance) rawSquare =
      some (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2, [(0, 1)]) := by
    decide +kernel
  rw [checkRaw_eq hx (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.GraphHomomorphismIdentificationMemNP
