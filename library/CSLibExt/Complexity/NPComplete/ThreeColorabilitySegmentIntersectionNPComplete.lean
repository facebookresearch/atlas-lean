/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersectionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersectionHardness
import CSLibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersectionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 3-COLORABILITY OF SEGMENT INTERSECTION GRAPHS is NP-complete

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY, comment [Ehrlich,
  Even, and Tarjan, 1976].
- G. Ehrlich, S. Even and R. E. Tarjan, "Intersection graphs of curves in the plane", Journal of
  Combinatorial Theory, Series B 21(1) (1976), 8-20, doi:10.1016/0095-8956(76)90022-8.
- P. Ossona de Mendez, "3-colorability and contacts of segments", Série du CAMS 171 (1999), 1-2,
  HAL hal-00008547 (Theorem 1: NP-complete even for contact graphs of segments in 4 directions,
  from the grid T-shape contact representation of planar graphs of H. de Fraysseix, P. Ossona de
  Mendez and P. Rosenstiehl, "On triangle contact graphs", Combinatorics, Probability and
  Computing 3 (1994), 233-246, doi:10.1017/S0963548300001139).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection

/-- **3-COLORABILITY OF SEGMENT INTERSECTION GRAPHS is NP-complete.** The input gives distinct
nondegenerate plane segments by their integer endpoints. The decision problem belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem threeColorabilitySegmentIntersection_npComplete :
    Cslib.Complexity.NPComplete threeColorabilitySegmentIntersectionDec :=
  Cslib.Complexity.NPComplete.mk threeColorabilitySegmentIntersection_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeColorabilitySegmentIntersection)

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection
