/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 3-DIMENSIONAL MATCHING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), 3-DIMENSIONAL MATCHING;
R. M. Karp, "Reducibility among combinatorial problems" (1972).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeDimensionalMatchingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching

/-!
# 3-DIMENSIONAL MATCHING is NP-complete

Three parts, each of size `n` (elements `0, …, n - 1`), and a list of triples. The question is
whether some subcollection of triples is a perfect matching: every element of every part
appears in exactly one chosen triple.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the remaining half of NP-completeness described in `WantedExt/README.md`:
membership in `Cslib.Complexity.NP`. The polynomial-time many-one reduction from SAT is proved as
`satDec_polyManyOneRed_threeDimensionalMatching` in
`CSLibExt.Complexity.NPComplete.ThreeDimensionalMatchingHardness`.
-/

/-- **3-DIMENSIONAL MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted threeDimensionalMatching_mem_NP :
    threeDimensionalMatchingDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching
