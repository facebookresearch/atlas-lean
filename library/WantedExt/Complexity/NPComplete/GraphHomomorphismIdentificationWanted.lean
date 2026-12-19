/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH HOMOMORPHISM (identification of nonadjacent vertices) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT52] GRAPH HOMOMORPHISM;
L. A. Levin, "Universal sequential search problems", Problemy Peredachi Informatsii 9(3)
(1973), 115-116; English translation in Problems of Information Transmission 9 (1973),
265-266.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphHomomorphismIdentificationDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismIdentification

/-!
# GRAPH HOMOMORPHISM (identification of nonadjacent vertices) is NP-complete

Garey and Johnson's [GT52]. Given graphs `G = (V₁, E₁)` and `H = (V₂, E₂)`, can a graph
isomorphic to `H` be obtained from `G` by a sequence of identifications of nonadjacent
vertices, where each step replaces two nonadjacent vertices `u, v` by a single vertex `w`
adjacent to exactly those vertices that were previously adjacent to at least one of `u` and
`v`?

This is not the plain homomorphism problem of `GraphHomomorphismWanted` (is there any
homomorphism `G → H`): here every vertex and every edge of `H` must come from `G`.

A sequence of identifications merges the vertices of `G` into classes, each an independent set
of `G` (two vertices are identified only when no edge joins their classes), and the result is
the quotient graph: two classes are adjacent exactly when some edge of `G` joins them.
Conversely, a partition of `V₁` into independent sets is realized by identifying the members
of each class one at a time. A graph isomorphic to `H` is obtained exactly when there is a
surjective map `f : V₁ → V₂` whose fibers are independent sets of `G` and whose quotient
`G.map f` (Mathlib's image graph: `x ≠ y` are adjacent when some edge of `G` joins `f⁻¹ x`
and `f⁻¹ y`) is `H`. The empty sequence is allowed, so `H ≅ G` is a yes-instance.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **GRAPH HOMOMORPHISM (identification of nonadjacent vertices) belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted graphHomomorphismIdentification_mem_NP :
    graphHomomorphismIdentificationDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GRAPH HOMOMORPHISM (identification of nonadjacent vertices).** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT52]; Levin (1973). -/
public theorem_wanted satDec_polyManyOneRed_graphHomomorphismIdentification :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphHomomorphismIdentificationDec

end MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismIdentification
