/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4FreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FixedKColorability
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# 3-COLORABILITY OF C4-FREE GRAPHS belongs to NP

On every bit string, `threeColorabilityC4FreeDec` is GRAPH 3-COLORABILITY
(`FixedKColorability.fixedKColorabilityDec 3`) together with a test that the graph has no induced
cycle on four vertices. Every vertex of the cycle `C_4` has a neighbour, so the test
`GraphColoring.exists_isPolyTime_isIndContained` decides this in polynomial time: it takes the
four vertices of a candidate copy only among the endpoints of listed edges, and never runs over
the vertex set, whose size is written in binary. The verifier of
`FixedKColorability.fixedKColorabilityDec_mem_NP 3`, joined with the negated test, is a verifier
for this problem.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4Free

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity (isPolyTime_fst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyCombinePair)
open GraphColoring (GraphColoringInstance)

-- On every bit string, the problem is 3-COLORABILITY together with the absence of an induced `C_4`.
private theorem restriction :
    ∃ t : List Bool → Bool, IsPolyTime t ∧ ∀ x, threeColorabilityC4FreeDec x = true ↔
      FixedKColorability.fixedKColorabilityDec 3 x = true ∧ t x = true := by
  classical
  obtain ⟨c4, hc, hc4⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (SimpleGraph.cycleGraph 4) (by decide)
  refine ⟨fun x => !c4 x, polyNotB hc, fun x => ?_⟩
  delta threeColorabilityC4FreeDec FixedKColorability.fixedKColorabilityDec
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => simp
  | some i =>
    by_cases hw : GraphColoring.WellFormed i
    · simp only [decide_eq_true_eq, WellFormed, ChromaticNumberHFreeGraphs.WellFormed,
        FixedKColorability.WellFormed, hw, true_and, Bool.not_eq_true', ← Bool.not_eq_true,
        hc4 x i hd hw]
      constructor
      · rintro ⟨⟨⟨-, h⟩, hk⟩, hf⟩
        exact ⟨⟨hk, hf⟩, h⟩
      · rintro ⟨⟨hk, hf⟩, h⟩
        exact ⟨⟨⟨by omega, h⟩, hk⟩, hf⟩
    · simp [WellFormed, ChromaticNumberHFreeGraphs.WellFormed, FixedKColorability.WellFormed, hw]

/-- **3-COLORABILITY OF C4-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeColorabilityC4Free_mem_NP :
    threeColorabilityC4FreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, h⟩ := restriction
  obtain ⟨p, R, hR, hiff⟩ := FixedKColorability.fixedKColorabilityDec_mem_NP 3
  refine ⟨p, fun q => R q && t q.1, polyCombinePair hR (isPolyTime_fst.comp ht), fun x => ?_⟩
  rw [h x, hiff x]
  simp only [Bool.and_eq_true, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4Free
