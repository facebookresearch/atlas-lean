/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 2-DIMENSIONAL CONSECUTIVE SETS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR19] 2-DIMENSIONAL CONSECUTIVE
SETS;
W. Lipski, Jr., "One more polynomial complete consecutive retrieval problem", Information
Processing Letters 6 (1977), 91-93, doi:10.1016/0020-0190(77)90034-5.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSets

/-!
# 2-DIMENSIONAL CONSECUTIVE SETS is NP-complete

INSTANCE: a finite alphabet `Σ` and a collection `C = {Σ₁, Σ₂, ..., Σₙ}` of subsets of `Σ`.
QUESTION: is there a partition of `Σ` into disjoint sets `X₁, X₂, ..., X_k` such that each `Xᵢ`
has at most one element in common with each `Σⱼ` and such that, for each `Σⱼ ∈ C`, there is an
index `l(j)` such that `Σⱼ` is contained in `X_{l(j)} ∪ X_{l(j)+1} ∪ ... ∪ X_{l(j)+|Σⱼ|-1}`?

The alphabet is `Σ = {0, ..., s - 1}`. Each subset `Σⱼ` is a list of symbols without
repetitions, so `|Σⱼ|` is its length. A partition into disjoint sets `X₀, X₁, ...` is given by
the index `g(x)` of the set containing each symbol `x`, i.e. `Xᵢ = {x ∈ Σ | g(x) = i}`;
indices start at `0`, and empty sets are allowed, as in Lipski's definition ("a sequence
X₁, ..., X_k of pairwise disjoint sets with X₁ ∪ ... ∪ X_k = X"). "Each `Xᵢ` has at most one
element in common with `Σⱼ`" says that `g` is injective on `Σⱼ`, and
`Σⱼ ⊆ X_l ∪ ... ∪ X_{l+|Σⱼ|-1}` says that `l ≤ g(x) < l + |Σⱼ|` for every `x ∈ Σⱼ`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP` (`twoDimensionalConsecutiveSets_mem_NP`) and a polynomial-time many-one
reduction `Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`), in
`satDec_polyManyOneRed_twoDimensionalConsecutiveSets`. `Cslib.Complexity.NPHard.of_polyManyOneRed`,
applied to `Cslib.Complexity.CookLevin.Hardness.satDec_npHard`, turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership.
-/

/-- **2-DIMENSIONAL CONSECUTIVE SETS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted twoDimensionalConsecutiveSets_mem_NP :
    twoDimensionalConsecutiveSetsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to 2-DIMENSIONAL CONSECUTIVE SETS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR19]; Lipski (1977). -/
public theorem_wanted satDec_polyManyOneRed_twoDimensionalConsecutiveSets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoDimensionalConsecutiveSetsDec

end MetaMathlibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSets
