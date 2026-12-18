/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# OREDANGO is NP-complete

Source:
T. Takahata, N. Minamikawa and T. Okuno, "Computational Complexity and Integer Programming
Formulation of the Oredango Puzzle", arXiv:2503.10393 (2025) (Section 1, rules (a)-(d) and
Theorem 1.1). In the source a skewer may also join diagonally adjacent circles (Section 1,
Figure 1, p. 2); NP-hardness of the side-adjacent form defined by `OredangoDefs.SideAdjacent` is
derived here (`oredangoDec_npHard`).
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OredangoDefs
import CSLibExt.Complexity.NPComplete.Oredango.Hardness
import CSLibExt.Complexity.NPComplete.Oredango.Membership

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Oredango

/-!
# OREDANGO is NP-complete

INSTANCE: an `m × n` grid (`m, n ≥ 1`) with white circles in some cells, joined by skewers, and
nonnegative integers in some circles. Each skewer is a chain of circles in which consecutive
circles are in side-adjacent cells; a circle joined to no other circle forms a skewer of length
zero, so every circle is on exactly one skewer; each circle holds at most one integer and each
skewer at most one circle with an integer. QUESTION: can some circles be colored black so that
(a) in any skewer, the number of black circles equals the integer inside its circles;
(b) in any skewer, no three consecutive circles have the same color (white or black);
(c) in any row of the grid, no three consecutive circles have the same color;
(d) in any column of the grid, no three consecutive circles have the same color?
In rows and columns, cells without circles are skipped.

This is the Oredango Decision Problem of Takahata, Minamikawa and Okuno restricted to side-adjacent
skewers (in the source a skewer may also join diagonally adjacent circles, Section 1, Figure 1,
p. 2). Takahata, Minamikawa and Okuno prove Oredango ASP-complete (Theorem 1.1): the problem of
finding another solution beyond `k` given ones is NP-complete for every `k ≥ 0`, and `k = 0` is
the decision problem.

The cells are pairs `(row, column)` with `row < m` and `column < n`. Each skewer is listed as its
circles in order along the skewer, together with its integer, if any, as a flag and a value (the
rules read the integer of a skewer, not the circle that holds it). The circles are all listed
cells. A coloring is a map `black` from cells to `Bool`. Three circles are consecutive in a row
when they lie in that row in increasing columns with no circle of the row strictly between
the first and second or between the second and third; columns likewise.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in `MetaMathlibExt.ComplexityTheory.NP`, plus
a polynomial-time many-one reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).

Membership (`Oredango/Membership.lean`): a certificate consists of a strictly lexicographically
sorted list of colored circles together with the color list along each skewer, verified in
polynomial time with a linear certificate length bound.

Hardness (`Oredango/Hardness.lean`): NP-hardness of the side-adjacent form is derived here by
composing the repository's SAT to 3-COLOR reduction (`Cslib.Complexity.Karp.reduceCol`) with a
direct reduction from 3-COLOR using only side-adjacent skewers of lengths 1 and 3. In Takahata,
Minamikawa and Okuno (2025, Section 2), skewers may also be diagonal (Section 1, Figure 1, p. 2)
and the 1-in-3SAT reduction outputs diagonal skewers in its G1 gadget (Section 2.2, Figure 6,
p. 5), so Theorem 1.1 does not cover this side-adjacent form.
-/

/-- **OREDANGO is NP-complete.** Source: Takahata, Minamikawa and Okuno (2025), Theorem 1.1.
Theorem 1.1 is stated for the puzzle whose skewers may also join diagonally adjacent circles
(Section 1, Figure 1, p. 2); NP-hardness of the side-adjacent form stated here is derived here
(`oredangoDec_npHard`). -/
public theorem oredango_npComplete :
    oredangoDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L oredangoDec :=
  ⟨oredangoDec_mem_NP, oredangoDec_npHard⟩

end MetaMathlibExt.Complexity.NPComplete.Oredango
