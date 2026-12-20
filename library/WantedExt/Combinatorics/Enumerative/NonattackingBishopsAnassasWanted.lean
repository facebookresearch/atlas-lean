/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
public import MathlibExt.Combinatorics.Enumerative.BishopsArshonReindex
public import MathlibExt.Combinatorics.Enumerative.AnassasBelowDiagonal
public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasSumAnassasBelowEq
public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasBishopsWhiteEqQuasi
public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasSumAnassasBelowEqPoly
public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasChooseMulChooseEqSumSantosBeta
public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasBishopsBlackEqQuasi
public import MathlibExt.Combinatorics.Enumerative.SquareBoardBishopPolynomial

/-!
# Counting nonattacking placements of bishops and anassas

Statements from Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and
Anassas*, Journal of Integer Sequences 28 (2025), Article 25.8.6 (preprint arXiv:2411.16492,
from which the definitions are taken).

* A board is a finite set of squares `(i, j) ∈ ℤ²`; a piece with basic moves `M` attacks along
  the lines through its square in the directions of `M`, so a placement is nonattacking when no
  two of its squares differ by a rational multiple of a move (`nonattackingPlacements`).
* `squareBoard m = [1, m]²`. The paper's white and black boards `W_m`, `K_m` are the
  diagonals of the white and black squares of `S_m` drawn as rows and columns, so rooks on
  `W_m` (resp. `K_m`) are bishops on the squares of `S_m` with `i + j` even (resp. odd); the
  counts `R_W`, `R_K` are taken in that form (`whiteSquares`, `blackSquares`; the single square
  of `S_1` is white).
* The bishop has moves `(1, 1), (-1, 1)`; the anassa `(0, 1), (1, 1)`, and "strictly below the
  main diagonal" means `j < i`.
* The paper uses the extended Stirling numbers of the second kind of Knuth, defined for all
  integer arguments by `{n, k} = [-k, -n]` (unsigned first kind) for negative arguments and `0`
  for mixed signs (`extStirlingSecond`); its associated Stirling numbers of the second kind
  `{{n, k}}` are the canonical `twoAssocStirlingSecond` (integer-valued), and `Ring.choose` is the
  binomial coefficient with arbitrary
  top argument.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-! ## Collapsible boards -/

/-! Theorem 1.2 (`jis-2025-25.8.6-thm-2`) is not stated: see the audit table. -/

/-! ## The bishop -/

end

end MetaMathlibExt
