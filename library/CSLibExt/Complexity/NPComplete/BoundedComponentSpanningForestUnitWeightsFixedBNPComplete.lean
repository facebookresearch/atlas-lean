/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedBDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedBHardness
import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedBMemNP

/-!
# BOUNDED COMPONENT SPANNING FOREST with unit weights is NP-complete for every fixed `B ≥ 3`
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB

/-- **BOUNDED COMPONENT SPANNING FOREST with unit weights is NP-complete for every fixed
`B ≥ 3`.** For each such natural number `B`, the decision problem on bitstrings with weight
bound `B` belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND10] BOUNDED COMPONENT SPANNING FOREST,
p. 208, comment.
M. E. Dyer and A. M. Frieze, "On the complexity of partitioning graphs into connected subgraphs",
Discrete Applied Mathematics 10 (1985), 139-153, doi:10.1016/0166-218X(85)90008-3,
Theorem 2.1(a). -/
public theorem boundedComponentSpanningForestUnitWeightsFixedB_npComplete (B : ℕ) (hB : 3 ≤ B) :
    Cslib.Complexity.NPComplete (boundedComponentSpanningForestUnitWeightsDec B) :=
  Cslib.Complexity.NPComplete.mk (boundedComponentSpanningForestUnitWeightsFixedB_mem_NP B hB)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_boundedComponentSpanningForestUnitWeightsFixedB B hB))

end MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB
