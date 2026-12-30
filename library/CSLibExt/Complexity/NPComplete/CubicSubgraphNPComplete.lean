/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.CubicSubgraphDefs
import CSLibExt.Complexity.NPComplete.CubicSubgraphMemNP
import CSLibExt.Complexity.NPComplete.CubicSubgraphSatDecPolyManyOneRedCubicSubgraph
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# CUBIC SUBGRAPH is NP-complete

This module proves `cubicSubgraph_npComplete`: CUBIC SUBGRAPH is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CubicSubgraph

/-- **CUBIC SUBGRAPH is NP-complete.** The decision problem CUBIC SUBGRAPH belongs to NP, and every
decision problem $L$ in NP has a polynomial-time many-one reduction to it.

It follows from `MetaMathlibExt.Complexity.NPComplete.CubicSubgraph.cubicSubgraph_mem_NP`
and `MetaMathlibExt.Complexity.NPComplete.CubicSubgraph.satDec_polyManyOneRed_cubicSubgraph`:
`Cslib.Complexity.NPHard.of_polyManyOneRed` carries the NP-hardness of SAT from
`Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete` along the reduction.

Source: derived here from the repository page `cubic-subgraph-np-complete.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/`
(subfolder `isomorphism-minors-and-subgraphs-with-a-property/isomorphism-and-subgraph-problems/`),
which credits [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness* (problem [GT32] CUBIC SUBGRAPH, credited there to V. Chvátal,
1976)][garey1979computers] (not read; unverified) and [I. A. Stewart, *Deciding whether a planar
graph has a cubic subgraph is NP-complete*][stewart1994deciding] (not read; unverified). -/
public theorem cubicSubgraph_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete cubicSubgraphDec :=
  ⟨cubicSubgraph_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cubicSubgraph⟩

end MetaMathlibExt.Complexity.NPComplete.CubicSubgraph
