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

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCover

/-!
# EXACT COVER is NP-complete

A universe of size `n` (elements `0, …, n - 1`) and a list of subsets. The question is whether
some subcollection covers every element exactly once.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **EXACT COVER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem_wanted exactCover_mem_NP :
    exactCoverDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to EXACT COVER.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EXACT COVER; R. M. Karp, "Reducibility among combinatorial problems"
(1972). -/
public theorem_wanted satDec_polyManyOneRed_exactCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec exactCoverDec

end MetaMathlibExt.Complexity.NPComplete.ExactCover
