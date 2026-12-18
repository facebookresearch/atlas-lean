/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EXACT COVER is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), EXACT COVER; R. M. Karp,
"Reducibility among combinatorial problems" (1972).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExactCoverDefs
public import CSLibExt.Complexity.NPComplete.ExactCoverMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCover

/-!
# EXACT COVER is NP-complete

A universe of size `n` (elements `0, …, n - 1`) and a list of subsets. The question is whether
some subcollection covers every element exactly once.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `exactCover_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.ExactCoverMemNP`.
-/

/-- **SAT reduces to EXACT COVER.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EXACT COVER; R. M. Karp, "Reducibility among combinatorial problems"
(1972). -/
public theorem_wanted satDec_polyManyOneRed_exactCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec exactCoverDec

end MetaMathlibExt.Complexity.NPComplete.ExactCover
