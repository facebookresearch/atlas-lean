/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONSECUTIVE SETS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR18] CONSECUTIVE SETS;
L. T. Kou, "Polynomial complete consecutive information retrieval problems", SIAM Journal on
Computing 6 (1977), 67-75, doi:10.1137/0206004.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.ConsecutiveSetsMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets

/-!
# CONSECUTIVE SETS is NP-complete

INSTANCE: a finite alphabet `Σ`, a collection `C = {Σ₁, Σ₂, ..., Σₙ}` of subsets of `Σ`, and a
positive integer `K`. QUESTION: is there a string `w ∈ Σ*` with `|w| ≤ K` such that, for each
`i`, the elements of `Σᵢ` occur in a consecutive block of `|Σᵢ|` symbols of `w`?

The alphabet is `Σ = {0, ..., s - 1}`. Each subset `Σᵢ` is a list of symbols without
repetitions, so `|Σᵢ|` is its length. The elements of `Σᵢ` occur in a consecutive block of
`|Σᵢ|` symbols of `w` exactly when some contiguous sublist (`List.IsInfix`) of `w` is a
permutation (`List.Perm`) of `Σᵢ`: a block of `|Σᵢ|` symbols containing the `|Σᵢ|` elements of
`Σᵢ` contains each exactly once. Symbols may repeat in `w`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the reduction from SAT. The membership theorem is `consecutiveSets_mem_NP`.
-/

/-- **SAT reduces to CONSECUTIVE SETS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Kou (1977) (abstract), where the problem is minimizing the
duplication of records so that the records relevant to every query are stored consecutively; reading
it as CONSECUTIVE SETS is this page's identification. -/
public theorem_wanted satDec_polyManyOneRed_consecutiveSets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consecutiveSetsDec

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets
