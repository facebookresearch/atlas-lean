/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ENSEMBLE COMPUTATION with sets of size at most 3 is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO9] ENSEMBLE COMPUTATION, comment
("Remains NP-complete even if each `c ∈ C` satisfies `|c| ≤ 3`. The analogous problem in which
`xᵢ` and `yᵢ` need not be disjoint for `1 ≤ i ≤ j` is also NP-complete under the same
restriction"); the entry's reference is "[Garey and Johnson, ——]. Transformation from VERTEX
COVER (see Section 3.2.2)", the book's Theorem 3.6.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EnsembleComputationSizeThreeDefs
public import CSLibExt.Complexity.NPComplete.EnsembleComputationSizeThree

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EnsembleComputationSizeThree

open MetaMathlibExt.Complexity.NPComplete.EnsembleComputation
  (EnsembleComputationInstance EnsembleComputationFeasible)

/-!
# ENSEMBLE COMPUTATION with sets of size at most 3 is NP-complete

INSTANCE: a collection `C` of subsets of a finite set `A`, each `c ∈ C` with `|c| ≤ 3`, and a
positive integer `J`. QUESTION: is there a sequence `S = (z₁ ← x₁ ∪ y₁, ..., zⱼ ← xⱼ ∪ yⱼ)` of
`j ≤ J` union operations, where each `xᵢ` and `yᵢ` is either `{a}` for some `a ∈ A` or `zₖ`
for some `k < i`, such that `xᵢ` and `yᵢ` are disjoint, `1 ≤ i ≤ j`, and such that for every
subset `c ∈ C` there exists some `zᵢ`, `1 ≤ i ≤ j`, that is identical to `c`?

This is ENSEMBLE COMPUTATION (`WantedExt.Complexity.NPComplete.EnsembleComputationWanted`)
restricted to members of `C` with at most three elements. The instance type
`EnsembleComputationInstance` and the question `EnsembleComputationFeasible` are those of that
module, used directly; `WellFormed` is that module's well-formedness strengthened by the
restriction.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from
SAT (`Cslib.CookLevin.satDec`), one of the two halves of NP-completeness described in
`WantedExt/README.md`. The theorem `ensembleComputationSizeThree_mem_NP`, membership in
`Cslib.Complexity.NP`, is proved in the module `EnsembleComputationSizeThree` of
`CSLibExt.Complexity.NPComplete`.
-/

/-- **SAT reduces to ENSEMBLE COMPUTATION with sets of size at most 3.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO9], comment. -/
public theorem_wanted satDec_polyManyOneRed_ensembleComputationSizeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec ensembleComputationSizeThreeDec

end MetaMathlibExt.Complexity.NPComplete.EnsembleComputationSizeThree
