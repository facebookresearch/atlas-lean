/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EXACT COVER BY 3-SETS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), EXACT COVER BY 3-SETS.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-!
# EXACT COVER BY 3-SETS is NP-complete

A universe of size `3q` (elements `0, …, 3q - 1`) and a list of three-element subsets. The
question is whether some subcollection covers every element exactly once.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **EXACT COVER BY 3-SETS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted exactCoverBy3Sets_mem_NP :
    exactCoverBy3SetsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to EXACT COVER BY 3-SETS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EXACT COVER BY 3-SETS. -/
public theorem_wanted satDec_polyManyOneRed_exactCoverBy3Sets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec exactCoverBy3SetsDec

end MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets
