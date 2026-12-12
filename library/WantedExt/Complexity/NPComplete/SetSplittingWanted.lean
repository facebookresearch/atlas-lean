/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SET SPLITTING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), SET SPLITTING (hypergraph
2-coloring); S. Lovasz, "Coverings and colorings of hypergraphs" (1973).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SetSplittingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetSplitting

/-!
# SET SPLITTING is NP-complete

A list of subsets of a universe of size `n`. The question is whether the universe can be split
into two parts so that every set meets both parts (hypergraph 2-colorability).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SET SPLITTING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted setSplitting_mem_NP :
    setSplittingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SET SPLITTING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SET SPLITTING (hypergraph 2-coloring); S. Lovasz, "Coverings and colorings
of hypergraphs" (1973). -/
public theorem_wanted satDec_polyManyOneRed_setSplitting :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec setSplittingDec

end MetaMathlibExt.Complexity.NPComplete.SetSplitting
