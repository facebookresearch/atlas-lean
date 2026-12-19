/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PERMUTATION GENERATION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS6] PERMUTATION GENERATION;
M. R. Garey, D. S. Johnson, G. L. Miller, and C. H. Papadimitriou, "The complexity of coloring
circular arcs and chords", SIAM Journal on Algebraic and Discrete Methods 1 (1980), 216-227,
doi:10.1137/0601025 (the word problem for products of symmetric groups);
H. U. Simon, "The word problem for products of symmetric groups", arXiv:2506.13655 (2025),
Section 3 (definition and Theorem 3.1, attributed to Garey, Johnson, Miller, and Papadimitriou).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PermutationGenerationDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGeneration

/-!
# PERMUTATION GENERATION is NP-complete

INSTANCE: a permutation `σ` of `{1, ..., N}` and a sequence `S₁, ..., Sₘ` of subsets of
`{1, ..., N}`. QUESTION: can `σ` be written as `σ = σ₁ σ₂ ⋯ σₘ`, where each `σᵢ` is a
permutation of `{1, ..., N}` fixing every element of `{1, ..., N} - Sᵢ`?

This is the word problem for products of symmetric groups of Garey, Johnson, Miller, and
Papadimitriou. Elements are `0, ..., N - 1`. The permutation `σ` is given by its list of images
`[σ 0, ..., σ (N - 1)]`; the factors are `Equiv.Perm (Fin N)`. The product `σ₁ σ₂ ⋯ σₘ` applies
`σ₁` first, then `σ₂`, and so on, as in the cited sources: the image of `x` is
`(List.ofFn τ).foldl (fun y s => s y) x`. As in the cited definition, `N ≥ 1` and `m ≥ 1`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **PERMUTATION GENERATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted permutationGeneration_mem_NP :
    permutationGenerationDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PERMUTATION GENERATION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey, Johnson, Miller and Papadimitriou (1980), as stated in
H. U. Simon, *The Word Problem for Products of Symmetric Groups*, arXiv:2506.13655, §3.1, Theorem
3.1(1) and reference [2]. -/
public theorem_wanted satDec_polyManyOneRed_permutationGeneration :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec permutationGenerationDec

end MetaMathlibExt.Complexity.NPComplete.PermutationGeneration
