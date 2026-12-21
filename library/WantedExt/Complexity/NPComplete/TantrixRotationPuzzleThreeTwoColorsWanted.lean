/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TANTRIX ROTATION PUZZLE with three or two colors is NP-complete

Source:
D. Baumeister and J. Rothe, "The three-color and two-color Tantrix rotation puzzle problems
are NP-complete via parsimonious reductions", Information and Computation 207 (2009),
1119-1139, doi:10.1016/j.ic.2009.03.001 (arXiv:0711.1827).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColorsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle

/-!
# TANTRIX ROTATION PUZZLE with three or two colors is NP-complete

Baumeister and Rothe's `k`-TRP for `k = 3` and `k = 2`: the Tantrix rotation puzzle of
`TantrixRotationPuzzleWanted` (positions, adjacency, rotations and the matching condition are
the same) with the tiles restricted to a tile set `T₃` or `T₂`.

- `T₃`: the Tantrix tiles whose line colors lie in a fixed set `C₃` of three colors, here red,
  yellow and blue (`0`, `1`, `2`); these are the 14 tiles of the paper's Table 3.
- `T₂`: for a fixed set `C₂` of two colors, here red and blue (`0`, `2`), the paper fixes the
  eight tiles of its Table 2 (the same color may be used for several lines), with color
  sequences `bbrrrr`, `rrbbbb`, `brrbrr`, `rbbrbb`, `rbrrrb`, `brbbbr`, `bbbbbb`, `rrrrrr`.

`T₂` is not contained in `T₃`, so the paper proves each problem NP-complete separately
(Corollaries 3.3 and 3.6 of the arXiv version).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states membership in `Cslib.Complexity.NP` for 3-TRP and the polynomial-time
many-one reductions from SAT (`Cslib.CookLevin.satDec`) to 3-TRP and to 2-TRP. Membership for
2-TRP, `twoColor_mem_NP`, is proved in
`CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleTwoColorMemNP`.
-/

/-- **The three-color Tantrix rotation puzzle (3-TRP) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted threeColor_mem_NP :
    threeColorDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to The three-color Tantrix rotation puzzle (3-TRP).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Baumeister and Rothe (2009). -/
public theorem_wanted satDec_polyManyOneRed_threeColor :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorDec

/-- **SAT reduces to The two-color Tantrix rotation puzzle (2-TRP).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Baumeister and Rothe (2009). -/
public theorem_wanted satDec_polyManyOneRed_twoColor :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoColorDec

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors
