/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKDefs
import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFourHardness
import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFourMaximumLengthBoundedEdgeDisjointPathsFourMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS with `K = 4` is NP-complete

This module proves `maximumLengthBoundedEdgeDisjointPathsFour_npComplete`: MAXIMUM LENGTH-BOUNDED
EDGE-DISJOINT PATHS with the length bound fixed at `K = 4` is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour

open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK

/-- **MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS with `K = 4` is NP-complete.** The decision
problem MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS with the length bound fixed at `K = 4` belongs
to NP, and every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

It follows from `maximumLengthBoundedEdgeDisjointPathsFour_mem_NP` and
`satDec_polyManyOneRed_maximumLengthBoundedEdgeDisjointPathsFour`, both in the namespace
`MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour`:
`Cslib.Complexity.NPHard.of_polyManyOneRed` carries the NP-hardness of SAT from
`Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete` along the reduction.

Source: derived here from the repository page `maximum-length-bounded-edge-disjoint-pat-2.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/`
(subfolder `hamiltonian-longest-induced-and-disjoint-paths/length-bounded-disjoint-paths/`), which
credits Bley and Neto (2010), Theorem 3 and its proof (not read; unverified) and Tovey (1984)
(not read; unverified) and [M. R. Garey and D. S. Johnson, *Computers and Intractability*
([ND41], comment (open there))][garey1979computers] (not read; unverified). -/
public theorem maximumLengthBoundedEdgeDisjointPathsFour_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete (fixedBoundDec 4) :=
  ⟨maximumLengthBoundedEdgeDisjointPathsFour_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumLengthBoundedEdgeDisjointPathsFour⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour
