/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarityDefs
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Membership
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.SatReduction
import CSLibExt.Computability.Complexity.Basic

/-!
# NP-completeness of rectilinear planarity testing

Membership uses a pair of ranked endpoint positions per input edge.
For hardness, reduce monotone three-SAT to balanced signed gates,
route the gates through a mesh, and replace the weighted links by
rectilinear graph pieces. The resulting reduction preserves the
Boolean answer even on malformed encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-- **RECTILINEAR PLANARITY TESTING is NP-complete.** Source: Garg and Tamassia (2001). -/
public theorem rectilinearPlanarity_npComplete :
    rectilinearPlanarityDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L rectilinearPlanarityDec :=
  Cslib.Complexity.NPComplete.mk memNP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      MonotoneThreeSat.monotoneThreeSat_npComplete.2 fromMonotone)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
