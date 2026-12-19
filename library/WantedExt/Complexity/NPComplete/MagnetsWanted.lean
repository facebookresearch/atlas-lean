/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAGNETS is NP-complete

Source:
J. Kölker, "The Magnets puzzle is NP-complete", Journal of Information Processing 20(3)
(2012), 707-708, doi:10.2197/ipsjjip.20.707 (Section 1, Theorem 1).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MagnetsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Magnets

/-!
# MAGNETS is NP-complete

Kölker's Magnets puzzle. INSTANCE: a `w × h` rectangle, a subdivision of this rectangle into
dominoes, and `2(w + h)` integers `rᵢ⁺, rᵢ⁻, cⱼ⁺, cⱼ⁻` for `i = 0, …, h - 1` and
`j = 0, …, w - 1`. QUESTION: can a value in `{-1, 0, +1}` be assigned to each square such that
(1) the two values in each domino sum to `0`; (2) every pair `(x, y)` of horizontally or
vertically adjacent values satisfies `x = y = 0 ∨ x ≠ y`; and (3) in each row `i`, `+1`
occurs `rᵢ⁺` times and `-1` occurs `rᵢ⁻` times, and in each column `j`, `+1` occurs `cⱼ⁺`
times and `-1` occurs `cⱼ⁻` times?

Squares are pairs `(i, j)` of a row `i < h` and a column `j < w`; adjacency is the grid
graph `pathGraph h □ pathGraph w`. Values are Mathlib's `SignType` (`-1`, `0`, `1`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to MAGNETS.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Kölker (2012), Theorem 1 (membership: a solution is a
certificate; hardness: a reduction from monotone 1-in-3 satisfiability). -/
public theorem_wanted satDec_polyManyOneRed_magnets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec magnetsDec

end MetaMathlibExt.Complexity.NPComplete.Magnets
