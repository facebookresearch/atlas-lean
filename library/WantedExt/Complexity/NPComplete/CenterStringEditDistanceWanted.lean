/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SAT reduces to CENTER STRING under the edit distance

Source:
F. Nicolas and E. Rivals, "Complexities of the centre and median string problems",
Combinatorial Pattern Matching (CPM 2003), Lecture Notes in Computer Science 2676 (2003),
315-327, doi:10.1007/3-540-44888-8_23 (Definition 2 and Theorem 4: the centre string problem
is NP-complete even if the alphabet is binary);
F. Nicolas and E. Rivals, "Hardness results for the center and median string problems under
the weighted and unweighted edit distances", Journal of Discrete Algorithms 3 (2005), 390-415,
doi:10.1016/j.jda.2004.08.015 (journal version).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CenterStringEditDistanceDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance

/-!
# SAT reduces to CENTER STRING under the edit distance

INSTANCE: a finite alphabet `Σ`, a nonempty finite list of strings `s₁, …, sₙ` over `Σ`, and a
non-negative integer `K`.
QUESTION: is there a string `t` over `Σ` with `d_E(t, sᵢ) ≤ K` for every `i`, where `d_E` is
the unit-cost edit (Levenshtein) distance, the smallest number of single-letter deletions,
insertions and substitutions transforming one string into the other? Equivalently, is the
radius `R(W) = inf_{γ ∈ Σ*} max_{w ∈ W} d_E(γ, w)` of `W = {s₁, …, sₙ}` at most `K`?

The alphabet is `Σ = {0, …, |Σ| - 1}`, given by its size, and strings are lists of letters.
The edit distance is CSLib's unit-cost Levenshtein distance
`(Cslib.Algorithms.Lean.editDistance x y).ret.distance`, which
`Cslib.Algorithms.Lean.editDistance_minimal` and `Cslib.Algorithms.Lean.editDistance_script_cost`
identify with the least cost of an edit script of deletions, insertions and substitutions.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.CenterStringEditDistanceMemNP`.
-/

/-- **SAT reduces to CENTER STRING under the edit distance.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Nicolas and Rivals (2003, 2005). -/
public theorem_wanted satDec_polyManyOneRed_centerStringEditDistance :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec centerStringEditDistanceDec

end MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance
