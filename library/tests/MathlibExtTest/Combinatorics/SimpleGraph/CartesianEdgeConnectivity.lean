/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CartesianEdgeConnectivity
import Mathlib.Tactic.NormNum

open Finset SimpleGraph

-- Two triangles joined by one bridge. Thickening the bridge by K₂ costs two edges,
-- whereas the minimum vertex degree in the product is three.
private abbrev dumbbell := SimpleGraph.fromRel (fun i j : Fin 6 =>
  (i < 3 ∧ j < 3) ∨ (3 ≤ i ∧ 3 ≤ j) ∨ (i = 2 ∧ j = 3))

private lemma con : dumbbell.Connected := by
  apply dumbbell.connected_iff_exists_forall_reachable.mpr
  refine ⟨2, fun b => ?_⟩
  have paths : ∀ b : Fin 6, 2 = b ∨ dumbbell.Adj 2 b ∨ (dumbbell.Adj 2 3 ∧ dumbbell.Adj 3 b) := by
    decide +kernel
  obtain eq | ab | ⟨ac, cb⟩ := paths b
  · exact eq ▸ Reachable.rfl
  · exact ab.reachable
  · exact ac.reachable.trans cb.reachable

private lemma conn_number {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.Connected) (S : Finset V)
    (hs : S.Nonempty) (hc : Sᶜ.Nonempty) (cut : (G.interedges S Sᶜ).card = 1) :
    G.edgeCutNumber = 1 := by
  have le := (G.le_edgeCutNumber_iff.mp le_rfl) S hs hc
  apply le_antisymm (le.trans_eq cut)
  exact (G.isEdgeConnected_iff_le_edgeCutNumber 1).mp (by simpa using h.preconnected)

private lemma dumbbell_one : dumbbell.edgeCutNumber = 1 :=
  conn_number con {0, 1, 2} (by decide) (by decide) (by decide +kernel)

private lemma k2_one : (⊤ : SimpleGraph (Fin 2)).edgeCutNumber = 1 :=
  conn_number (connected_top_iff.mpr inferInstance) {0} (by decide) (by decide) (by decide +kernel)

example : (dumbbell □ (⊤ : SimpleGraph (Fin 2))).edgeCutNumber = 2 ∧
    ((⊤ : SimpleGraph (Fin 2)) □ dumbbell).edgeCutNumber = 2 := by
  have d : dumbbell.minDegree = 2 := by decide +kernel
  have e : (⊤ : SimpleGraph (Fin 2)).minDegree = 1 := by decide +kernel
  constructor
  · rw [edgeCutNumber_boxProd, dumbbell_one, k2_one, d, e]; decide
  · rw [edgeCutNumber_boxProd, dumbbell_one, k2_one, d, e]; decide

-- On K₃ □ K₄ it is cheaper to isolate a vertex (five edges) than to lift either
-- factor cut (eight or nine). Verify robustness under four deletions but not five.
private lemma complete_three : (⊤ : SimpleGraph (Fin 3)).edgeCutNumber = 2 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have upper := (G.le_edgeCutNumber_iff.mp le_rfl) {0} (by decide) (by decide)
  refine le_antisymm (upper.trans_eq (by decide +kernel)) (G.le_edgeCutNumber_iff.mpr ?_)
  exact (by decide +kernel : ∀ S : Finset (Fin 3), S.Nonempty → Sᶜ.Nonempty →
    2 ≤ (G.interedges S Sᶜ).card)

private lemma complete_four : (⊤ : SimpleGraph (Fin 4)).edgeCutNumber = 3 := by
  let G : SimpleGraph (Fin 4) := ⊤
  have upper := (G.le_edgeCutNumber_iff.mp le_rfl) {0} (by decide) (by decide)
  refine le_antisymm (upper.trans_eq (by decide +kernel)) (G.le_edgeCutNumber_iff.mpr ?_)
  exact (by decide +kernel : ∀ S : Finset (Fin 4), S.Nonempty → Sᶜ.Nonempty →
    3 ≤ (G.interedges S Sᶜ).card)

example : let P := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 4))
    P.IsEdgeConnected 5 ∧ ¬P.IsEdgeConnected 6 := by
  let P := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 4))
  have five : P.edgeCutNumber = 5 := by
    dsimp only [P]; rw [edgeCutNumber_boxProd, complete_three, complete_four]
    decide +kernel
  change P.IsEdgeConnected (5 : ℕ) ∧ ¬P.IsEdgeConnected (6 : ℕ)
  rw [P.isEdgeConnected_iff_le_edgeCutNumber, P.isEdgeConnected_iff_le_edgeCutNumber, five]
  decide

-- On a singleton the declared natural value is 0 even though every deletion preserves reachability.
example (G : SimpleGraph Unit) : G.edgeCutNumber = 0 ∧ G.IsEdgeConnected ⊤ := by
  refine ⟨?_, IsEdgeConnected.of_subsingleton⟩
  classical
  unfold edgeCutNumber
  dsimp only
  apply Eq.trans (congrArg sInf ?_) Nat.sInf_empty
  ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨S, ⟨a, ha⟩, ⟨b, hb⟩, -⟩
  simp only [Finset.mem_compl] at hb; exact hb ((Subsingleton.elim a b) ▸ ha)

-- Nontrivial but disconnected: a two-vertex edgeless factor and a two-vertex complete factor.
example : ((⊥ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).edgeCutNumber = 0 := by
  rw [edgeCutNumber_boxProd]
  have z : (⊥ : SimpleGraph (Fin 2)).edgeCutNumber = 0 := by
    have h := ((⊥ : SimpleGraph (Fin 2)).le_edgeCutNumber_iff.mp le_rfl) {0}
      (by decide) (by decide)
    exact Nat.eq_zero_of_le_zero (h.trans (by decide))
  simp [z]

-- A client needs only finiteness and nontriviality for the full deletion threshold.
example {V : Type*} [Finite V] [Nontrivial V] (G : SimpleGraph V) (k : ℕ∞) :
    G.IsEdgeConnected k ↔ k ≤ (G.edgeCutNumber : ℕ∞) :=
  G.isEdgeConnected_iff_le_edgeCutNumber_enat k
