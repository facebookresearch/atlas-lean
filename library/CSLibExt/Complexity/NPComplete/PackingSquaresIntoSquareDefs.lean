/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.StripPackingDefs

/-!
# PACKING SQUARES INTO A SQUARE: definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.PackingSquaresIntoSquareWanted` use, moved here from that module so
that their proofs can import them from `CSLibExt`.

INSTANCE: positive integer side lengths `s₁, ..., sₙ` and a positive integer `s`. QUESTION: can
the `n` squares of sides `s₁, ..., sₙ` be packed into the square of side `s`, axis-parallel and
without overlap (interiors pairwise disjoint)?

This is the special case of STRIP PACKING (`StripPackingDefs`) in which every rectangle is a
square `sⱼ × sⱼ` and the strip has width `s` and height bound `s`; the question is that module's
`StripPackingFeasible` on the instance `([(s₁, s₁), ..., (sₙ, sₙ)], s, s)`: the squares are
placed, without rotation (a square is unchanged by it), at integer positions inside the
`s × s` square, and any two are separated horizontally or vertically. Integer positions lose
nothing: pushing every square of a packing down and then to the left as far as possible makes
each coordinate of a lower-left corner a sum of side lengths.

Leung, Tam, Wong, Young and Chin prove that deciding whether a set of squares can be packed into
a larger square is strongly NP-complete, answering a question of Li and Cheng. Membership in NP:
the positions are a certificate.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
J. Y.-T. Leung, T. W. Tam, C. S. Wong, G. H. Young and F. Y. L. Chin, "Packing squares into a
square", Journal of Parallel and Distributed Computing 10 (1990), 271-275,
doi:10.1016/0743-7315(90)90019-L.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare

open StripPacking (StripPackingFeasible)

/-- An instance: the side lengths `s₁, ..., sₙ` of the squares and the side `s` of the
container. -/
abbrev PackingSquaresIntoSquareInstance := List ℕ × ℕ

/-- The STRIP PACKING instance of the squares in an `s × s` square: rectangles `(sⱼ, sⱼ)`, strip
width `s`, height bound `s`. -/
def toStripPacking (i : PackingSquaresIntoSquareInstance) : StripPacking.StripPackingInstance :=
  (i.1.map fun a => (a, a), i.2, i.2)

/-- Well-formedness of an instance: every side length is positive, and so is `s`. -/
def WellFormed (i : PackingSquaresIntoSquareInstance) : Prop :=
  (∀ a ∈ i.1, 0 < a) ∧ 0 < i.2

/-- The squares can be packed into the `s × s` square (`StripPackingFeasible` of
`toStripPacking`). -/
def PackingSquaresIntoSquareFeasible (i : PackingSquaresIntoSquareInstance) : Prop :=
  StripPackingFeasible (toStripPacking i)

open Classical in
/-- PACKING SQUARES INTO A SQUARE as a decision problem over bitstrings. -/
noncomputable def packingSquaresIntoSquareDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PackingSquaresIntoSquareInstance) x with
  | some i => decide (WellFormed i ∧ PackingSquaresIntoSquareFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare
