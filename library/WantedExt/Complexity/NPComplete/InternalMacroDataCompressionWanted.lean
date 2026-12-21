/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# INTERNAL MACRO DATA COMPRESSION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR23] INTERNAL MACRO DATA
COMPRESSION, p. 232 (references [Storer, 1977], [Storer and Szymanski, 1978]; transformation
from VERTEX COVER);
J. A. Storer and T. G. Szymanski, "Data compression via textual substitution", Journal of the
ACM 29 (1982), 928-951, doi:10.1145/322344.322346.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionMemNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompression

/-!
# INTERNAL MACRO DATA COMPRESSION is NP-complete

INSTANCE: an alphabet `Σ`, a string `s ∈ Σ*`, a pointer cost `h ∈ Z⁺`, and a bound `B ∈ Z⁺`.
QUESTION: is there a single string `C ∈ (Σ ∪ {pᵢ : 1 ≤ i ≤ |s|})*` such that
`|C| + (h - 1) · (number of occurrences of pointers in C) ≤ B` and such that there is a way of
identifying pointers with substrings of `C` so that `s` can be obtained from `C` by using `C`
as both the compressed string and the dictionary string in the manner indicated in [SR22]
EXTERNAL MACRO DATA COMPRESSION?

Internal and external compression share the definitions in
`CSLibExt.Complexity.NPComplete.MacroDataCompressionDefs`:
the instance type, `WellFormed` (`s` over `{0, …, k - 1}`, `h` and `B` positive), the symbols
(`Sum.inl a` a letter, `Sum.inr j` the pointer `p_{j+1}`), `IsOver`, `pointerCount`, and the
replacement step `ReplaceStep`. The manner of [SR22] is: pointers are identified with
substrings of the dictionary string (here `C` itself), and `s` is obtained from the compressed
string by repeatedly replacing pointers by their substrings (`Relation.ReflTransGen` of
`ReplaceStep`). A substring of `C` may contain pointers, which later steps replace in turn.
Every well-formed instance with `B ≥ |s|` is a yes-instance by taking `C = s`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionMemNP`. The remaining statement is
a polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to INTERNAL MACRO DATA COMPRESSION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR23]; Storer and Szymanski
(1982). -/
public theorem_wanted satDec_polyManyOneRed_internalMacroDataCompression :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec internalMacroDataCompressionDec

end MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompression
