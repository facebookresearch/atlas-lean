/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DECODING OF LINEAR CODES is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS7] DECODING OF LINEAR CODES;
E. R. Berlekamp, R. J. McEliece, and H. C. A. van Tilborg, "On the inherent intractability of
certain coding problems", IEEE Transactions on Information Theory 24 (1978), 384-386,
doi:10.1109/TIT.1978.1055873 (COSET WEIGHTS).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DecodingOfLinearCodesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes

open Matrix

/-!
# DECODING OF LINEAR CODES is NP-complete

INSTANCE: an `n × m` matrix `A = (aᵢⱼ)` of 0's and 1's, a vector `y = (y₁, ..., yₘ)` of 0's
and 1's, and a positive integer `K`. QUESTION: is there a 0-1 vector `x = (x₁, ..., xₙ)` with
no more than `K` 1's such that, for `1 ≤ j ≤ m`, `∑ᵢ xᵢ aᵢⱼ ≡ yⱼ (mod 2)`?

The matrix and vectors are read over `ZMod 2`, so the congruences are the vector equation
`x ᵥ* A = y` (Mathlib's `Matrix.vecMul`), and the number of 1's of `x` is Mathlib's
`hammingNorm x`. This is the COSET WEIGHTS problem of Berlekamp, McEliece, and van Tilborg.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **DECODING OF LINEAR CODES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted decodingOfLinearCodes_mem_NP :
    decodingOfLinearCodesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to DECODING OF LINEAR CODES.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MS7]; Berlekamp, McEliece, and
van Tilborg (1978). -/
public theorem_wanted satDec_polyManyOneRed_decodingOfLinearCodes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec decodingOfLinearCodesDec

end MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes
