/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedDiameterSpanningTreeFixedDBoundedDiameterSpanningTreeFixedDMemNP
import Mathlib.Tactic.FinCases

/-! # Tests for fixed-diameter spanning tree membership in NP -/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTreeFixedD

open BitstringEncoding
open BoundedDiameterSpanningTree
  (BoundedDiameterSpanningTreeInstance BoundedDiameterSpanningTreeFeasible Graph weight endpoints)

/-- The mixed-weight star on four vertices with diameter bound `4` and budget `b`. -/
private abbrev starWith (b : ℕ) : BoundedDiameterSpanningTreeInstance :=
  (4, [(0, 1, 1), (0, 2, 2), (3, 0, 1)], 4, b)

private lemma starWellFormed : WellFormed 4 (starWith 4) := by
  unfold WellFormed BoundedDiameterSpanningTree.WellFormed endpoints starWith
  decide

open Classical in
private lemma starEdgeFinset (b : ℕ) :
    (Graph (starWith b)).edgeFinset = ({s(0, 1), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset]
    change (Graph (starWith b)).Adj u v ↔ _
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> simp [starWith, endpoints]

open Classical in
private lemma starWeight (b : ℕ) :
    ∑ e ∈ (Graph (starWith b)).edgeFinset, weight (starWith b) e = 4 := by
  rw [starEdgeFinset]
  have h₁ : weight (starWith b) s(0, 1) = 1 := rfl
  have h₂ : weight (starWith b) s(0, 2) = 2 := rfl
  have h₃ : weight (starWith b) s(0, 3) = 1 := rfl
  simp [Finset.sum_insert, h₁, h₂, h₃]

private lemma starFeasible : BoundedDiameterSpanningTreeFeasible (starWith 4) := by
  classical
  let G := Graph (starWith 4)
  have hEdge := starEdgeFinset 4
  have hConn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v => ?_⟩
    fin_cases v
    · exact ⟨.nil⟩
    all_goals
      apply SimpleGraph.Adj.reachable
      change s(0, _) ∈ G.edgeSet
      rw [← SimpleGraph.mem_edgeFinset, hEdge]
      simp
  refine ⟨G, le_rfl, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hConn, ?_⟩, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hEdge]
    simp
  · exact (starWeight 4).le
  · intro u v p hp
    have hl := hp.length_lt_natCard
    simp only [Nat.card_fin] at hl
    exact hl.le

private lemma poorStarInfeasible : ¬ BoundedDiameterSpanningTreeFeasible (starWith 3) := by
  classical
  rintro ⟨T, hsub, htree, hb, _⟩
  have hcard : T.edgeFinset.card = 3 := by
    have hc := htree.card_edgeFinset
    change T.edgeFinset.card + 1 = Fintype.card (Fin 4) at hc
    simp only [Fintype.card_fin] at hc
    omega
  have hEdge : T.edgeFinset = (Graph (starWith 3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · exact SimpleGraph.edgeFinset_mono hsub
    · rw [hcard, starEdgeFinset]
      decide
  change (∑ e ∈ T.edgeFinset, weight (starWith 3) e) ≤ 3 at hb
  rw [hEdge, starWeight] at hb
  omega

-- The NP verifier has a bounded witness on the mixed-weight star, and no bounded witness
-- for a malformed encoding, an invalid budget, or a budget too small for any spanning tree.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode (starWith 4)).length ∧
        R (bitEncode (starWith 4), w)) ∧
      ¬ (∃ w : List Bool, w.length ≤ p.eval 0 ∧ R ([], w)) ∧
      ¬ (∃ w : List Bool, w.length ≤ p.eval (bitEncode (starWith 0)).length ∧
        R (bitEncode (starWith 0), w)) ∧
      ¬ (∃ w : List Bool, w.length ≤ p.eval (bitEncode (starWith 3)).length ∧
        R (bitEncode (starWith 3), w)) := by
  obtain ⟨p, R, hpoly, h⟩ := boundedDiameterSpanningTreeFixedD_mem_NP 4 (by decide)
  refine ⟨p, R, hpoly, (h _).mp ?_, fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
  · simp [boundedDiameterSpanningTreeFixedDDec, starWellFormed, starFeasible]
  · have he : bitDecode (α := BoundedDiameterSpanningTreeInstance) [] = none := rfl
    simpa [boundedDiameterSpanningTreeFixedDDec, he] using (h []).mpr hw
  · have hn : ¬ WellFormed 4 (starWith 0) := by
      unfold WellFormed BoundedDiameterSpanningTree.WellFormed endpoints starWith
      decide
    simpa [boundedDiameterSpanningTreeFixedDDec, hn] using (h _).mpr hw
  · simpa [boundedDiameterSpanningTreeFixedDDec, poorStarInfeasible] using (h _).mpr hw

example : boundedDiameterSpanningTreeFixedDDec 5 ∈ Cslib.Complexity.NP :=
  boundedDiameterSpanningTreeFixedD_mem_NP 5 (by decide)

end MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTreeFixedD
