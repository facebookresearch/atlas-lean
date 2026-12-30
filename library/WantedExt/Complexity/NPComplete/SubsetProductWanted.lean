/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SUBSET PRODUCT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), SUBSET PRODUCT.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.SubsetSum
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SubsetProductDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SubsetProduct

/-!
# SUBSET PRODUCT is NP-complete

A list of positive natural numbers and a target `T`. The question is whether some sublist has
product exactly `T`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The remaining statement is a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SUBSET SUM (`Cslib.Complexity.Karp.subsetSumDec`). Membership in NP is proved in
`CSLibExt.Complexity.NPComplete.SubsetProductMemNP`.
-/

/-- **SUBSET SUM reduces to SUBSET PRODUCT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SUBSET PRODUCT. -/
public theorem_wanted subsetSumDec_polyManyOneRed_subsetProduct :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.subsetSumDec subsetProductDec

end MetaMathlibExt.Complexity.NPComplete.SubsetProduct
