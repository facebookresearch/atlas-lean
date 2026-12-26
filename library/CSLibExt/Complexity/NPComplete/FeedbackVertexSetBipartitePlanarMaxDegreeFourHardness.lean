/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFourDefs
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.PolynomialOutput
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to feedback vertex set on bipartite planar graphs of degree at most four

Pad the dense formula to a rectangle. Each crossing cell passes an assignment bit vertically
and accumulates a clause disjunction horizontally. Replace variables by even cycles and
clauses by cliques. In the resulting graph a tight vertex cover records the assignment and
one satisfied literal per clause. The subdivided fans convert that cover to a feedback set,
adding three deletions per disk. The drawing is a proof of planarity, not part of the output.

The decision problem uses `FeedbackVertexSetDefs` directly, with the planar degree condition
written out. The reduction needs no hardness result for the planar parent problem.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour

open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open FeedbackVertexSet (FeedbackVertexSetInstance FeedbackVertexSetFeasible Graph)
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense
open BitstringEncoding

private def step (front q b : Bool) : Bool × List Bool :=
  (q && b, if q then (if front && b then [true] else []) else if front then [] else [b])

private def part (front : Bool) : List Bool → List Bool :=
  StreamScan.scan (step front) (fun _ => []) true

private theorem split (front : Bool) (n : ℕ) (w : List Bool) :
    part front (List.replicate n true ++ false :: w) =
      if front then List.replicate n true else w := by
  have tail (l : List Bool) :
      StreamScan.scan (step front) (fun _ => []) false l = if front then [] else l := by
    induction l with
    | nil => simp [StreamScan.scan]
    | cons b bs ih =>
      rw [StreamScan.scan]
      cases front <;> simpa [step] using ih
  unfold part
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, StreamScan.scan]
    rw [show step front true false = (false, []) by cases front <;> rfl]
    exact tail w
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, StreamScan.scan]
    cases front <;> simpa [step] using ih

private noncomputable def emit (w : List Bool) : FeedbackVertexSetInstance :=
  if w.length = 0 then (1, [], 1) else
    Cell.instanceOf (part true (part false w)).length (part true w).length
      (part false (part false w))

private theorem poly_emit : PolyRaw emit := by
  have p (b) : PolyRaw (part b) := PolyRaw.of_bits (StreamScan.polyScan _ _ _)
  have z := ((PolyRaw.length (α := Bool)).pair (PolyRaw.const 0)).comp PolyRaw.natEq
  have h := Cell.poly_instanceOf ((p false).comp (p true)) (p true) ((p false).comp (p false))
  refine (PolyRaw.ite z (PolyRaw.const (1, [], 1)) h).congr fun w => ?_
  simp only [emit, decide_eq_true_eq]

private theorem empty_yes : WellFormed (1, [], 1) ∧ FeedbackVertexSetFeasible (1, [], 1) := by
  classical
  let G : SimpleGraph (Fin 1) := Graph (1, [], 1)
  have hg : G.IsAcyclic := SimpleGraph.IsAcyclic.of_subsingleton
  have hp : G.IsPlanar := by
    exact .inr ⟨fun _ => (0, 0), Function.injective_of_subsingleton _,
      fun _ _ h => (h.ne (Subsingleton.elim _ _)).elim,
      fun _ _ _ _ h => (h.ne (Subsingleton.elim _ _)).elim⟩
  have hd (v : Fin 1) : G.degree v ≤ 4 := by
    have h := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at h
    omega
  exact ⟨⟨⟨by simp [FeedbackVertexSet.WellFormed], hp, hd⟩, hg.isBipartite, by decide⟩,
    ∅, by simp, hg.induce _⟩

private theorem correct (w : List Bool) :
    denseSatDec w = feedbackVertexSetBipartitePlanarMaxDegreeFourDec
      (bitEncode (emit (padDense w))) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, feedbackVertexSetBipartitePlanarMaxDegreeFourDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  by_cases h : decodeCNF w = []
  · have he : emit (padDense w) = (1, [], 1) := by simp [padDense, h, emit]
    rw [he]
    exact ⟨fun _ => empty_yes, fun _ => ⟨[], by simp [h, cnfSat]⟩⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simp [h])
    have he : emit (padDense w) = Cell.instanceOf (decodeCNF w).length (w.length / 2)
        (paddedBits (w.length / 2) (decodeCNF w)) := by
      simp [padDense, h, emit, split]
    rw [he]
    have hv := Cell.correct (decodeCNF_clause_length_le w) hm hn
    exact ⟨fun hs => ⟨hv.1, hv.2.mpr hs⟩, fun hs => hv.2.mp hs.2⟩

/-- **SAT reduces to FEEDBACK VERTEX SET on bipartite planar graphs of maximum degree 4.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per ISGCI (graphclasses.org, class gc_1153, bipartite ∩
maximum degree 4 ∩ planar), Feedback vertex set is NP-complete, citing its reference note 1593
(Feedback vertex set is NP-complete on planar graphs of maximum degree 4, and subdividing each edge
once gives the bipartite case; V. B. Le). -/
public theorem satDec_polyManyOneRed_feedbackVertexSetBipartitePlanarMaxDegreeFour :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetBipartitePlanarMaxDegreeFourDec := by
  refine (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans ?_
  exact ⟨fun w => bitEncode (emit (padDense w)),
    (isPolyTime_padDense.comp poly_emit.isPolyTime).comp KeyTheorems.PHCollapse.polyEncode,
    correct⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour
