/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM CARDINALITY KEY is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR26] MINIMUM
CARDINALITY KEY;
C. L. Lucchesi and S. L. Osborn, "Candidate keys for relations", Journal of
Computer and System Sciences 17 (1978), 270-279,
doi:10.1016/0022-0000(78)90009-0.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumCardinalityKeyDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey

/-!
# MINIMUM CARDINALITY KEY is NP-complete

INSTANCE: a set `A` of attribute names, a collection `F` of functional dependencies (ordered
pairs of subsets of `A`), and a positive integer `M`. QUESTION: is there a key of cardinality
`M` or less for the relational system `⟨A, F⟩`, that is, a subset `K ⊆ A` with `|K| ≤ M` such
that `(K, A)` belongs to the closure `F*` of `F` under Armstrong's axioms?

The attributes are `A = {0, ..., a - 1}`, as `Fin a`. Each functional dependency is a pair of
attribute lists, read as the dependency `Cslib.Databases.FD` between the two attribute sets.
`(K, A) ∈ F*` is `Cslib.Databases.IsSuperkey F K` from `CSLibExt.Databases.FunctionalDependencies`:
the dependency `K → A` is derivable from `F` with Armstrong's axioms (`Cslib.Databases.Derives`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MINIMUM CARDINALITY KEY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted minimumCardinalityKey_mem_NP :
    minimumCardinalityKeyDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINIMUM CARDINALITY KEY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR26]; Lucchesi and Osborn
(1978). -/
public theorem_wanted satDec_polyManyOneRed_minimumCardinalityKey :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCardinalityKeyDec

end MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey
