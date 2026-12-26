/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.KouMarkowskyBerman
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the Kou–Markowsky–Berman heuristic

The triangle on `{0, 1, 2}` has edge weights `w{0,1} = w{1,2} = 1` and `w{0,2} = 5`, which violate
the triangle inequality. For the terminals `{0, 2}`, the metric completion is one edge of weight
`d(0, 2) = 2`, and the heuristic replaces it by the path `0 - 1 - 2` through the nonterminal `1`.
Every output avoids the heavy edge, one terminal gives the edgeless output, no terminal gives no
output, and with zero weights both the path and the direct edge are outputs.
-/

namespace Cslib.Algorithms.Lean.Approximation.KouMarkowskyBerman

open scoped BigOperators NNReal ENNReal
open SimpleGraph
open Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST (Costs)
open Cslib.Algorithms.Lean.MinimumSpanningTree (IsMinimumSpanningTree)

private abbrev K3 : SimpleGraph (Fin 3) := ⊤

private noncomputable def w : Sym2 (Fin 3) → ℝ≥0 := fun e => if e = s(0, 2) then 5 else 1

private noncomputable def w0 : Sym2 (Fin 3) → ℝ≥0 := fun _ => 0

private def R02 : Finset (Fin 3) := {0, 2}

private def p012 : K3.Walk 0 2 :=
  Walk.cons (show K3.Adj 0 1 by decide) (Walk.cons (show K3.Adj 1 2 by decide) Walk.nil)

/-! ### The weights and their shortest-path distances -/

example : w s(0, 1) + w s(1, 2) < w s(0, 2) := by
  norm_num [w, Sym2.eq_iff]

private theorem weight_p012 : p012.weight w = 2 := by
  norm_num [p012, w, Sym2.eq_iff, one_add_one_eq_two]

-- A potential that rises by at most the weight of each edge bounds the weight of every walk.
private theorem le_weight_of_potential {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ≥0)
    (φ : V → ℝ≥0) (hφ : ∀ x y, G.Adj x y → φ y ≤ φ x + w s(x, y)) {u v : V} (p : G.Walk u v) :
    φ v ≤ φ u + p.weight w := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.weight_cons, ← add_assoc]
    exact ih.trans (add_le_add (hφ _ _ h) le_rfl)

private theorem weightedDist_zero_two : K3.weightedDist w 0 2 = 2 := by
  refine le_antisymm ?_ (le_iInf fun p => ?_)
  · simpa [weight_p012] using weightedDist_le_walk w p012
  · have hφ : ∀ x y : Fin 3, K3.Adj x y →
        ((y : ℕ) : ℝ≥0) ≤ ((x : ℕ) : ℝ≥0) + w s(x, y) := by
      intro x y _
      fin_cases x <;> fin_cases y <;> norm_num [w, Sym2.eq_iff]
    have h := le_weight_of_potential w (fun x : Fin 3 => ((x : ℕ) : ℝ≥0)) hφ p
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, zero_add] at h
    exact_mod_cast h

example : (shortestPathCosts K3 w).weight 0 2 = 2 := by
  simp [shortestPathCosts, weightedDist_zero_two, ENNReal.toNNReal_ofNat]

private theorem weight_w0 {u v : Fin 3} (p : K3.Walk u v) : p.weight w0 = 0 := by
  induction p with
  | nil => rfl
  | cons h p ih => rw [Walk.weight_cons, ih]; simp [w0]

private theorem weightedDist_w0 (u v : Fin 3) (p : K3.Walk u v) : K3.weightedDist w0 u v = 0 :=
  nonpos_iff_eq_zero.mp ((weightedDist_le_walk w0 p).trans_eq (by rw [weight_w0, ENNReal.coe_zero]))

-- Zero-weight edges are allowed, and distinct vertices may then be at distance zero.
example : (shortestPathCosts K3 w0).weight 0 1 = 0 := by
  simp [shortestPathCosts, weightedDist_w0 0 1 (show K3.Adj 0 1 by decide).toWalk]

/-! ### Outputs for the terminals `{0, 2}` -/

private def c0 : R02 := ⟨0, by decide⟩
private def c2 : R02 := ⟨2, by decide⟩

private theorem mem_R02 (a : R02) : (a : Fin 3) = 0 ∨ (a : Fin 3) = 2 := by
  simpa [R02] using a.2

private theorem eq_two_of_ne {a b : R02} (hab : a ≠ b) (ha : (a : Fin 3) = 0) :
    (b : Fin 3) = 2 :=
  (mem_R02 b).resolve_left fun hb => hab (Subtype.ext (ha.trans hb.symm))

private theorem eq_zero_of_ne {a b : R02} (hab : a ≠ b) (ha : (a : Fin 3) ≠ 0) :
    (b : Fin 3) = 0 :=
  (mem_R02 b).resolve_right fun hb =>
    hab (Subtype.ext (((mem_R02 a).resolve_left ha).trans hb.symm))

-- The walk `0 - 1 - 2`, or its reverse, between the two terminals.
private def viaOne (a b : R02) (hab : a ≠ b) : K3.Walk a b :=
  if ha : (a : Fin 3) = 0 then p012.copy ha.symm (eq_two_of_ne hab ha).symm
  else p012.reverse.copy ((mem_R02 a).resolve_left ha).symm (eq_zero_of_ne hab ha).symm

private theorem viaOne_reverse (a b : R02) (hab : a ≠ b) :
    viaOne b a hab.symm = (viaOne a b hab).reverse := by
  by_cases ha : (a : Fin 3) = 0
  · have hb : (b : Fin 3) ≠ 0 := by rw [eq_two_of_ne hab ha]; decide
    simp only [viaOne, dite_eq_left ha, dite_eq_right hb, Walk.reverse_copy]
  · simp only [viaOne, dite_eq_right ha, dite_eq_left (eq_zero_of_ne hab ha), Walk.reverse_copy,
      Walk.reverse_reverse]

private theorem edges_viaOne (a b : R02) (hab : a ≠ b) (e : Sym2 (Fin 3)) :
    e ∈ (viaOne a b hab).edges ↔ e = s(0, 1) ∨ e = s(1, 2) := by
  by_cases ha : (a : Fin 3) = 0
  · simp [viaOne, dite_eq_left ha, Walk.edges_copy, p012]
  · simp [viaOne, dite_eq_right ha, Walk.edges_copy, p012, Sym2.eq_swap, or_comm]

private theorem isPath_viaOne (a b : R02) (hab : a ≠ b) : (viaOne a b hab).IsPath := by
  have hp : p012.IsPath := by simp [p012, Walk.cons_isPath_iff]
  by_cases ha : (a : Fin 3) = 0
  · simpa [viaOne, dite_eq_left ha, Walk.isPath_copy] using hp
  · simpa [viaOne, dite_eq_right ha, Walk.isPath_copy, Walk.isPath_reverse_iff] using hp

private theorem weight_viaOne (u : Sym2 (Fin 3) → ℝ≥0) (a b : R02) (hab : a ≠ b) :
    (viaOne a b hab).weight u = p012.weight u := by
  by_cases ha : (a : Fin 3) = 0
  · simp [viaOne, dite_eq_left ha, Walk.weight, Walk.edges_copy]
  · simp only [viaOne, dite_eq_right ha]
    rw [← Walk.weight_reverse u p012]
    simp [Walk.weight, Walk.edges_copy]

private theorem graphCost_eq_sum (d : Costs (Fin 3)) {S : Finset (Fin 3)} (G : SimpleGraph S)
    [Fintype G.edgeSet] :
    d.graphCost G = ∑ e ∈ G.edgeFinset, d.edgeCost (e.map Subtype.val) := by
  unfold Costs.graphCost
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

-- Every tree on the two terminals has one edge, which joins them.
private theorem graphCost_R02 (u : Sym2 (Fin 3) → ℝ≥0) {U : SimpleGraph R02} (hU : U.IsTree) :
    (shortestPathCosts K3 u).graphCost U = (shortestPathCosts K3 u).weight 0 2 := by
  classical
  have hcard : U.edgeFinset.card = 1 := by
    have h := hU.card_edgeFinset
    have hR : Fintype.card R02 = 2 := by decide
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hmem : e ∈ U.edgeSet := by simp [← mem_edgeFinset, he]
  rw [graphCost_eq_sum, he, Finset.sum_singleton]
  induction e using Sym2.ind with
  | mk x y =>
    have hxy : x ≠ y := U.ne_of_adj hmem
    rw [Sym2.map_mk, Costs.edgeCost_mk]
    by_cases hx : (x : Fin 3) = 0
    · rw [hx, eq_two_of_ne hxy hx]
    · rw [(mem_R02 x).resolve_left hx, eq_zero_of_ne hxy hx, (shortestPathCosts K3 u).symmetric]

private theorem isMinimumSpanningTree_starGraph (u : Sym2 (Fin 3) → ℝ≥0) :
    IsMinimumSpanningTree (metricCompletion K3 u R02) (starGraph c0) := by
  change IsMinimumSpanningTree ((shortestPathCosts K3 u).completeEdgeWeight R02) _
  rw [Costs.isMinimumSpanningTree_iff_graphCost]
  refine ⟨isTree_starGraph _, fun U hU => ?_⟩
  rw [graphCost_R02 u (isTree_starGraph _), graphCost_R02 u hU]

private def H012 : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 1), s(1, 2)}

-- The path through `1` is an output whenever it is a shortest path from `0` to `2`.
private theorem isOutput_H012 (u : Sym2 (Fin 3) → ℝ≥0)
    (hu : K3.weightedDist u 0 2 = p012.weight u) : IsKouMarkowskyBermanOutput K3 u R02 H012 := by
  refine ⟨starGraph c0, isMinimumSpanningTree_starGraph u,
    fun a b h => viaOne a b ((starGraph c0).ne_of_adj h),
    fun a b h => ⟨isPath_viaOne a b _, ?_⟩, fun a b h => viaOne_reverse a b _, ?_⟩
  · have hab := (starGraph c0).ne_of_adj h
    rw [weight_viaOne]
    by_cases ha : (a : Fin 3) = 0
    · rw [ha, eq_two_of_ne hab ha, hu]
    · rw [(mem_R02 a).resolve_left ha, eq_zero_of_ne hab ha, weightedDist_comm, hu]
  · ext e
    simp only [H012, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, edges_viaOne]
    constructor
    · rintro ⟨he, -⟩
      exact ⟨c0, c2, starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩, he⟩
    · rintro ⟨a, b, h, he⟩
      refine ⟨he, ?_⟩
      rcases he with rfl | rfl <;> simp

example : IsKouMarkowskyBermanOutput K3 w R02 H012 :=
  isOutput_H012 w (by rw [weightedDist_zero_two, weight_p012]; rfl)

example : ∃ H, IsKouMarkowskyBermanOutput K3 w R02 H :=
  exists_isKouMarkowskyBermanOutput connected_top w ⟨0, by decide⟩

private def c1 : (Finset.univ : Finset (Fin 3)) := ⟨1, Finset.mem_univ _⟩

-- The Steiner tree `0 - 1 - 2`, a star at the nonterminal `1`, weighs `2`.
private theorem sum_starGraph_c1 {_ : Fintype (starGraph c1).edgeSet} :
    ∑ e ∈ (starGraph c1).edgeFinset, w (e.map Subtype.val) = 2 := by
  have hcard : (starGraph c1).edgeFinset.card = 2 := by
    have h := (isTree_starGraph c1).card_edgeFinset
    simp only [Fintype.card_coe, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0)), Finset.sum_const, hcard]
  · norm_num
  · intro e he
    induction e using Sym2.ind with
    | mk x y =>
      obtain ⟨hxy, hx | hy⟩ := starGraph_adj.mp (mem_edgeFinset.mp he)
      · subst hx
        simp [w, c1]
      · subst hy
        simp [w, c1]

-- By the 2-approximation bound against that Steiner tree, every output for `{0, 2}` connects the
-- terminals but avoids the edge `{0, 2}` of weight `5 > 2 · 2`.
example {H : SimpleGraph (Fin 3)} (hH : IsKouMarkowskyBermanOutput K3 w R02 H) :
    H.Reachable 0 2 ∧ ¬H.Adj 0 2 := by
  obtain ⟨hconn, hle⟩ := kouMarkowskyBerman_two_approx connected_top hH
  refine ⟨hconn 0 (by decide) 2 (by decide), fun h02 => ?_⟩
  have h := hle Finset.univ (starGraph c1) (Finset.subset_univ _) (isTree_starGraph c1)
    fun x y hxy => (top_adj _ _).mpr fun e => (starGraph c1).ne_of_adj hxy (Subtype.ext e)
  refine absurd h (not_le.mpr ?_)
  calc _ = (2 : ℝ≥0) * 2 := by rw [sum_starGraph_c1]
    _ < w s(0, 2) := by norm_num [w]
    _ ≤ _ := Finset.single_le_sum (fun _ _ => zero_le)
      (by simpa only [mem_edgeFinset, mem_edgeSet] using h02)

/-! ### One terminal, no terminal and ties -/

private def R1 : Finset (Fin 3) := {1}

-- With one terminal, the minimum spanning tree has no edge and the empty graph is an output.
example (u : Sym2 (Fin 3) → ℝ≥0) : IsKouMarkowskyBermanOutput K3 u R1 ⊥ := by
  have hs (a b : R1) : a = b :=
    Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)
  refine ⟨⊥, ?_, fun a b h => h.elim, fun a b h => h.elim, fun a b h => h.elim, ?_⟩
  · change IsMinimumSpanningTree ((shortestPathCosts K3 u).completeEdgeWeight R1) ⊥
    rw [Costs.isMinimumSpanningTree_iff_graphCost]
    have : Nonempty R1 := ⟨⟨1, by decide⟩⟩
    refine ⟨⟨⟨fun a b => ?_⟩, isAcyclic_bot⟩, fun U _ => ?_⟩
    · rw [hs a b]
    · classical
      rw [graphCost_eq_sum, edgeFinset_bot, Finset.sum_empty]
      exact zero_le
  · ext e
    simp

-- With no terminal there is no minimum spanning tree, hence no output.
example (u : Sym2 (Fin 3) → ℝ≥0) (H : SimpleGraph (Fin 3)) :
    ¬IsKouMarkowskyBermanOutput K3 u ∅ H := by
  rintro ⟨T, hT, -⟩
  obtain ⟨⟨x, hx⟩⟩ :=
    ((shortestPathCosts K3 u).isMinimumSpanningTree_iff_graphCost.mp hT).1.connected.nonempty
  simp at hx

-- With zero weights, the path `0 - 1 - 2` and the direct edge `{0, 2}` are both shortest paths,
-- and both choices give outputs.
example : IsKouMarkowskyBermanOutput K3 w0 R02 H012 :=
  isOutput_H012 w0 (by rw [weightedDist_w0 0 2 p012, weight_w0, ENNReal.coe_zero])

private def H02 : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 2)}

example : IsKouMarkowskyBermanOutput K3 w0 R02 H02 := by
  have hadj (a b : R02) (h : (starGraph c0).Adj a b) : K3.Adj a b :=
    (top_adj _ _).mpr fun e => (starGraph c0).ne_of_adj h (Subtype.ext e)
  refine ⟨starGraph c0, isMinimumSpanningTree_starGraph w0, fun a b h => (hadj a b h).toWalk,
    fun a b h => ⟨(hadj a b h).isPath_toWalk, ?_⟩, fun a b h => ?_, ?_⟩
  · rw [weightedDist_w0 _ _ (hadj a b h).toWalk, weight_w0, ENNReal.coe_zero]
  · simp [Adj.toWalk]
  · ext e
    simp only [H02, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
    constructor
    · rintro ⟨rfl, -⟩
      exact ⟨c0, c2, starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩, rfl⟩
    · rintro ⟨a, b, h, rfl⟩
      have hab := (starGraph c0).ne_of_adj h
      refine ⟨?_, by simpa using fun e => hab (Subtype.ext e)⟩
      by_cases ha : (a : Fin 3) = 0
      · rw [ha, eq_two_of_ne hab ha]
      · rw [(mem_R02 a).resolve_left ha, eq_zero_of_ne hab ha, Sym2.eq_swap]

end Cslib.Algorithms.Lean.Approximation.KouMarkowskyBerman
