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
folded onto an edge with an isolated vertex, which passes with the images of the endpoints and with
a list that is short or has other entries at repeated endpoints, and fails when the images identify
the endpoints of an edge and when an edge of `H` is not covered; an instance with `2 ^ 64` vertices
whose short certificate passes; an edge that cannot cover an edge and an isolated vertex; a vertex
with no vertex to go to; and an instance whose vertex count is written with a noncanonical code.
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

-- The images of the endpoints of the four edges, in order.
private abbrev squareCert : List ℕ := [0, 1, 1, 0, 0, 1, 1, 0]

example : Check squareFold squareCert := by decide

-- So the problem accepts the instance.
example : graphHomomorphismIdentificationDec (bitEncode squareFold) = true := by
  simpa [graphHomomorphismIdentificationDec, bitDecode_bitEncode] using
    check_sound (i := squareFold) (c := squareCert) (by decide)

-- Only the first occurrences of the vertices `0`, `1`, `2` and `3` among the endpoints are read, at
-- positions `0`, `1`, `3` and `5`; a missing entry counts as `0`.
example : Check squareFold [0, 1, 7, 0, 7, 1, 7, 7] := by decide

example : Check squareFold [0, 1, 1, 0, 0, 1] := by decide

example : ¬ Check squareFold [0, 1, 1, 0] := by decide

-- Images that identify the endpoints of the edges `0 - 1` and `1 - 2` fail, and so do the images
-- above when `H` has a second edge `1 - 2`, which no edge of `G` covers.
example : ¬ Check squareFold [0, 0, 0, 0, 0, 1, 1, 0] := by decide

example : ¬ Check (5, [(0, 1), (1, 2), (2, 3), (3, 0)], 3, [(0, 1), (1, 2)]) squareCert := by decide

-- An edge with `2 ^ 64 - 2` isolated vertices folds onto an edge with `2 ^ 64 - 3` isolated
-- vertices. The certificate lists only the images of the two endpoints of the edge.
private abbrev hugeFold : GraphHomomorphismIdentificationInstance :=
  (2 ^ 64, [(0, 1)], 2 ^ 64 - 1, [(0, 1)])

example : Check hugeFold [0, 1] := by decide

example : graphHomomorphismIdentificationDec (bitEncode hugeFold) = true := by
  simpa [graphHomomorphismIdentificationDec, bitDecode_bitEncode] using
    check_sound (i := hugeFold) (c := [0, 1]) (by decide)

-- An edge cannot be folded onto an edge with an isolated vertex: no map from two vertices onto
-- three. The comparison of the numbers of isolated vertices then fails.
private abbrev tooFew : GraphHomomorphismIdentificationInstance := (2, [(0, 1)], 3, [(0, 1)])

example : graphHomomorphismIdentificationDec (bitEncode tooFew) = false := by
  have h : ¬ GraphHomomorphismIdentificationFeasible tooFew := by
    rintro ⟨f, hf, -, -⟩
    have := Fintype.card_le_of_surjective f hf
    simp at this
  simp [graphHomomorphismIdentificationDec, bitDecode_bitEncode, h]

example : ¬ Check tooFew [0, 1] := by decide

-- With no vertex in `H`, `G` must have none: for one vertex and no edges the check fails, although
-- `H` has no more isolated vertices than `G`.
example : ¬ Check (1, [], 0, []) [] := by decide

-- The 4-cycle folded onto an edge, with `n₂ = 2` written as `[false]`, a code that decodes to
-- `2` but is not the canonical code `[false, true]`. The problem accepts it, since it is defined
-- on the decoded instance.
private def rawSquare : List Bool :=
  delimit (encodeNat 4) ++ (delimit (bitEncode ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (ℕ × ℕ))) ++
    (delimit [false] ++ bitEncode ([(0, 1)] : List (ℕ × ℕ))))

example : graphHomomorphismIdentificationDec rawSquare = true := by
  have hx : bitDecode (α := GraphHomomorphismIdentificationInstance) rawSquare =
      some (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2, [(0, 1)]) := by
    decide +kernel
  simpa [graphHomomorphismIdentificationDec, hx] using
    check_sound (i := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2, [(0, 1)])) (c := squareCert)
      (by decide)

end CSLibExtTest.Complexity.NPComplete.GraphHomomorphismIdentificationMemNP
