/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFourMemNP
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder

/-!
# Tests for CONNECTED VERTEX COVER on planar graphs of maximum degree 4

A star with four leaves has a short certificate on arbitrarily many vertices. A star with five
leaves, two disjoint edges, whose covers are not connected, and the complete graph on five vertices,
which is not planar, have none. A bit string that encodes no instance has none either.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFourMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFour

private abbrev Instance := ConnectedVertexCoverPlanarMaxDegreeFourInstance

-- The star with centre `0` and the given leaves, on `n + 6` vertices, with the bound `1`.
private abbrev star (n : ℕ) (leaves : List ℕ) : Instance := (n + 6, leaves.map (0, ·), 1)

private abbrev twoEdges : Instance := (4, [(0, 1), (2, 3)], 4)

private abbrev k5 : Instance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], 4)

private theorem adj_iff {i : Instance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem star_adj {n : ℕ} {l : List ℕ} {u v : Fin (n + 6)} (h : (Graph (star n l)).Adj u v) :
    u.val = 0 ∧ v.val ∈ l ∨ v.val = 0 ∧ u.val ∈ l := by
  simpa [eq_comm, and_comm] using (adj_iff.mp h).2

private theorem star_wellFormed (n : ℕ) : WellFormed (star n [1, 2, 3, 4]) := by
  classical
  refine ⟨by simp, SimpleGraph.VisibleOrder.planar (x := Fin.val) (y := Fin.val)
    ⟨Fin.val_injective, Fin.val_injective, fun a b c d _ hcd h₁ _ _ => ?_⟩, fun v => ?_, by simp,
    by simp⟩
  · rcases star_adj hcd with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding]
    refine (Finset.card_le_card (t := if v.val = 0 then {1, 2, 3, 4} else {0}) fun a ha => ?_).trans
      (by split_ifs <;> decide)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp ha
    have := star_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    split_ifs with hv <;> simp_all

private theorem star_feasible (n : ℕ) (l : List ℕ) :
    ConnectedVertexCoverPlanarMaxDegreeFourFeasible (star n l) := by
  refine ⟨{0}, by simp, fun u v huv => ?_, ?_⟩
  · rw [Finset.coe_singleton]
    exact (star_adj huv).imp (fun h => Fin.ext h.1) fun h => Fin.ext h.1
  · rw [Finset.coe_singleton]
    exact (SimpleGraph.connected_iff _).mpr ⟨fun u v => by rw [Subsingleton.elim u v], ⟨0, rfl⟩⟩

private theorem twoEdges_not_feasible :
    ¬ConnectedVertexCoverPlanarMaxDegreeFourFeasible twoEdges := by
  rintro ⟨s, -, hcov, hconn⟩
  have side : ∀ u v : Fin 4, (Graph twoEdges).Adj u v → (u.val < 2 ↔ v.val < 2) := by
    simp only [adj_iff]
    decide
  have key {u v : s} (h : ((Graph twoEdges).induce (s : Set (Fin 4))).Reachable u v) :
      u.val.val < 2 ↔ v.val.val < 2 := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons h _ ih => exact (side _ _ h).trans ih
  have h₁ := hcov (adj_iff.mpr (by decide) : (Graph twoEdges).Adj 0 1)
  have h₂ := hcov (adj_iff.mpr (by decide) : (Graph twoEdges).Adj 2 3)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    simpa using key (hconn ⟨_, h₁⟩ ⟨_, h₂⟩)

private theorem star_not_wellFormed : ¬WellFormed (star 0 [1, 2, 3, 4, 5]) := by
  classical
  refine fun h => absurd (h.2.2.1 0) (not_le.mpr (lt_of_lt_of_le (by decide)
    (Finset.card_le_card (s := {1, 2, 3, 4, 5}) fun w hw => ?_)))
  rw [SimpleGraph.mem_neighborFinset, adj_iff]
  revert w
  decide

private theorem k5_adj {u v : Fin 5} : (Graph k5).Adj u v ↔ u ≠ v := by
  rw [adj_iff]
  revert u v
  decide

private theorem k5_not_isPlanar : ¬(Graph k5).IsPlanar := by
  rw [show Graph k5 = ⊤ from SimpleGraph.ext (by ext u v; exact k5_adj)]
  intro h
  have := (SimpleGraph.IsPlanar.degree_sum_bounds _ h (by simp)).1
  simp at this

open Classical in
-- `k5` has degrees at most `4` and a connected vertex cover of at most `4` vertices.
example : (∀ v, (Graph k5).degree v ≤ 4) ∧ ConnectedVertexCoverPlanarMaxDegreeFourFeasible k5 := by
  refine ⟨fun v => Nat.le_of_lt_succ ((Graph k5).degree_lt_card_verts v), Finset.univ.erase 4,
    by simp, fun u v h => ?_, (SimpleGraph.connected_iff _).mpr ⟨fun u v => ?_, ⟨0, by simp⟩⟩⟩
  · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    exact not_and_or.mp fun he => k5_adj.mp h (he.1.trans he.2.symm)
  · by_cases h : u = v
    · rw [h]
    · exact SimpleGraph.Adj.reachable (k5_adj.mpr fun he => h (Subtype.ext he))

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ n, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (star n [1, 2, 3, 4])).length ∧
      V (bitEncode (star n [1, 2, 3, 4]), w) = true) ∧
    (∀ i ∈ [star 0 [1, 2, 3, 4, 5], twoEdges, k5], ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode i).length → V (bitEncode i, w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → V ([true], w) = false := by
  obtain ⟨p, V, hV, hv⟩ := connectedVertexCoverPlanarMaxDegreeFour_mem_NP
  have reject {x : List Bool} (hx : connectedVertexCoverPlanarMaxDegreeFourDec x = false)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : V (x, w) = false :=
    Bool.eq_false_iff.mpr fun h => by simp [(hv x).mpr ⟨w, hw, h⟩] at hx
  refine ⟨p, V, hV, fun n => (hv _).mp ?_, fun i hi => reject ?_, reject (x := [true]) (by rfl)⟩
  · simp only [connectedVertexCoverPlanarMaxDegreeFourDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨star_wellFormed n, star_feasible n _⟩
  · simp only [connectedVertexCoverPlanarMaxDegreeFourDec, bitDecode_bitEncode,
      decide_eq_false_iff_not, not_and]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    exacts [fun h => absurd h star_not_wellFormed, fun _ => twoEdges_not_feasible,
      fun h => absurd h.2.1 k5_not_isPlanar]

end CSLibExtTest.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFourMemNP
