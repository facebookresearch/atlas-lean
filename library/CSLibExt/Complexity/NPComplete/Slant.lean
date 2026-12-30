/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SLANT is NP-complete

Source:
J. Lynch and J. Spalding-Jamieson, "Slant/Gokigen Naname is NP-complete, and some variations are
in P", arXiv:2502.13536 (2025) (Section 1: the rules; Theorem 7).
-/
module

public import CSLibExt.Complexity.NPComplete.SlantDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.Slant.Hardness
import CSLibExt.Complexity.NPComplete.Slant.Membership

public section

namespace MetaMathlibExt.Complexity.NPComplete.Slant

/-!
# SLANT is NP-complete

INSTANCE: a Slant board, that is, a square grid some of whose vertices carry a number in
`{0, 1, 2, 3, 4}`. QUESTION: can every square be given one of its two diagonals so that the
diagonals form no cycle and every numbered vertex is an end of exactly as many diagonals as its
number says?

Lynch and Spalding-Jamieson give these rules in Section 1 and prove the NP-completeness for
`n × n` boards in Theorem 7; the boards here are `H × W` (Section 3 also treats `n × m` boards),
and the square boards are among them.

The board is given explicitly by its vertices, row by row: entry `c` of row `r` is
`(numbered, number)` for the vertex `(r, c)`, with `number = 0` when the vertex is unnumbered. A
board with `H + 1` rows of `W + 1` vertices has the `H · W` squares `(r, c)`, `r < H`, `c < W`. A
filling `d : ℕ → ℕ → Bool` puts in square `(r, c)` the diagonal `(r, c) – (r + 1, c + 1)` when
`d r c = true` and `(r, c + 1) – (r + 1, c)` otherwise. `diagGraph` is the graph of these
diagonals on the vertices; the cycle constraint is Mathlib's `SimpleGraph.IsAcyclic`, and the
number of diagonals adjacent to a vertex is the number of its neighbors in that graph (the four
squares around a vertex join it to four different vertices).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).

The two parts are `slantDec_mem_NP` (`Slant/Membership.lean`) and `slantDec_npHard`
(`Slant/Hardness.lean`). Their proofs are derived here.
-/

/-- **SLANT is NP-complete.** Source: Lynch and Spalding-Jamieson (2025), Theorem 7. -/
public theorem slant_npComplete :
    slantDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L slantDec :=
  ⟨slantDec_mem_NP, slantDec_npHard⟩

end MetaMathlibExt.Complexity.NPComplete.Slant
