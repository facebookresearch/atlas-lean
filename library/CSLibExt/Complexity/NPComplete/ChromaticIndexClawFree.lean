/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeColoring
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.ClawFreeIndependencePoly
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# CHROMATIC INDEX for claw-free graphs belongs to NP

The certificate is the same as for EDGE COLORING. The additional conditions on the instance
are a positive color bound and the absence of an induced claw.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexClawFree

open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)

@[expose] public section

/-- Well-formedness of an instance: a well-formed EDGE COLORING instance (a simple edge list on
the vertices `0, ..., n - 1`) whose graph is claw-free, and `0 < K`. -/
def WellFormed (i : EdgeColoringInstance) : Prop :=
  EdgeColoring.WellFormed i ∧
    (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).IsClawFree ∧ 0 < i.2.2

open Classical in
/-- CHROMATIC INDEX for claw-free graphs as a decision problem over bitstrings. -/
noncomputable def chromaticIndexClawFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := EdgeColoringInstance) x with
  | some i => decide (WellFormed i ∧ EdgeColoringFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyCombinePair)

/-- **CHROMATIC INDEX for claw-free graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem chromaticIndexClawFree_mem_NP :
    chromaticIndexClawFreeDec ∈ Cslib.Complexity.NP := by
  have neighbors : ∀ a, ∃ b, (SimpleGraph.starGraph (0 : Fin 4)).Adj a b := by
    simp only [SimpleGraph.starGraph_adj]
    decide
  obtain ⟨t, ht, hs⟩ := GraphColoring.exists_isPolyTime_isIndContained _ neighbors
  have hpos : IsPolyTime fun x => decide (0 < decodeNat (afterFrame (afterFrame x))) :=
    polyNatLt (Complexity.KeyTheorems.PHCollapse.polyConst []) (polyAfterFrame.comp polyAfterFrame)
  let check := fun x => !t x && decide (0 < decodeNat (afterFrame (afterFrame x)))
  have hcheck : IsPolyTime check := IsPolyTime.combine Bool.and (polyNotB ht) hpos
  obtain ⟨p, R, hR, h⟩ := EdgeColoring.edgeColoring_mem_NP
  refine ⟨p, fun q => R q && check q.1,
    polyCombinePair hR (Cslib.Complexity.isPolyTime_fst.comp hcheck), fun x => ?_⟩
  simp only [Bool.and_eq_true, ← and_assoc, exists_and_right, ← h x]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  delta chromaticIndexClawFreeDec EdgeColoring.edgeColoringDec
  cases hx : bitDecode (α := EdgeColoringInstance) x with
  | none => simp
  | some i =>
    -- The induced-subgraph test is specified only for valid edge lists.
    by_cases hw : EdgeColoring.WellFormed i
    · have noClaw : (!t x) = true ↔ (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).IsClawFree := by
        rw [SimpleGraph.isClawFree_iff_not_isIndContained, Bool.not_eq_true', Bool.eq_false_iff]
        exact not_congr (hs x i hx hw)
      have hk : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
        Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
      simp only [decide_eq_true_eq, noClaw, hk]
      simp only [WellFormed, hw, true_and]
      exact and_comm
    · simp [WellFormed, hw]

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexClawFree
