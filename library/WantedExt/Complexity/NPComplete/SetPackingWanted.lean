/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SET PACKING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), SET PACKING; R. M. Karp,
"Reducibility among combinatorial problems" (1972).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SetPackingDefs
public import CSLibExt.Complexity.NPComplete.SetPackingIndSetDecPolyManyOneRedSetPacking

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetPacking

/-!
# SET PACKING is NP-complete

A list of subsets of a universe of size `n` and a bound `K`. The question is whether at least
`K` of the subsets are pairwise disjoint. The chosen sublist must have no duplicate sets: two
copies of the same set do not count as disjoint.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The polynomial-time many-one reduction is proved and re-exported by the public
import above; only NP membership remains wanted here.
-/

/-- **SET PACKING belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem_wanted setPacking_mem_NP :
    setPackingDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.SetPacking
