/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STRING BARCODING is NP-complete

Source:
G. Lancia and R. Rizzi, "The approximability of the String Barcoding problem", Algorithms for
Molecular Biology 1 (2006), article 12, doi:10.1186/1748-7188-1-12 (problem introduced by
S. Rash and D. Gusfield, "String barcoding: uncovering optimal virus signatures", RECOMB 2002,
doi:10.1145/565196.565229).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.StringBarcoding

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StringBarcoding

/-!
# STRING BARCODING is NP-complete

INSTANCE: a finite alphabet `Σ`, a set `V = {v₁, ..., vₙ}` of strings over `Σ`, and an integer
`K`. QUESTION: is there a testing set `Π` of at most `K` strings over `Σ`, that is, a set `Π`
such that for every pair `vᵢ, vⱼ` with `i < j` some `π ∈ Π` is a substring of `vᵢ` or of `vⱼ`
but not of both? Equivalently, the barcodes of the `vᵢ` (the vectors recording which members
of `Π` occur in `vᵢ` as substrings) are pairwise distinct.

Rash and Gusfield (2002) introduced the problem and left the complexity of this unconstrained
version (no bound on the length of the probes `π`) open; Lancia and Rizzi (2006) prove it
NP-complete, already for binary alphabets.

The alphabet is `Σ = {0, ..., |Σ| - 1}`, given by its size; strings are lists of letters, and
"substring" is a contiguous block, `List.IsInfix` (`π <:+: v`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Only membership in `Cslib.Complexity.NP` remains wanted here. The reduction
`satDec_polyManyOneRed_stringBarcoding` is proved in
`CSLibExt.Complexity.NPComplete.StringBarcoding`.
-/

/-- **STRING BARCODING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted stringBarcoding_mem_NP :
    stringBarcodingDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.StringBarcoding
