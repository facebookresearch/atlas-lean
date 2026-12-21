/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.RandomlyMatchable
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.Pi

namespace RandomlyMatchableTest
open SimpleGraph SimpleGraph.RandomMatching

-- Both families, including their overlap at K₂; none needs a search over matchings.
example : Extends (⊤ : SimpleGraph (Fin 6)) := complete_extends (by rw [Nat.card_fin]; decide)
private instance : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj := fun x y =>
  inferInstanceAs (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft))
example : check (completeBipartiteGraph (Fin 3) (Fin 3)) (.inr 2) = true := by decide +kernel
example : check (⊤ : SimpleGraph (Fin 2)) 0 = true := by decide +kernel

private abbrev path := pathGraph 4
private instance : DecidableRel path.Adj := fun x y =>
  decidable_of_iff _ (pathGraph_adj (u := x) (v := y)).symm
private def middle := path.subgraphOfAdj (show path.Adj 1 2 from pathGraph_adj.mpr (by decide))
private theorem middle_max : Maximal Subgraph.IsMatching middle := by
  apply (maximal_iff_no_free_edge (Subgraph.IsMatching.subgraphOfAdj _)).mpr
  change ∀ ⦃x y : Fin 4⦄, x ∉ ({1, 2} : Set _) → y ∉ ({1, 2} : Set _) → ¬path.Adj x y
  decide +kernel
example : ¬Extends path := by
  intro h; have perf := extends_iff.mp h middle middle_max
  have t := perf.2 0; change 0 ∈ ({1, 2} : Set (Fin 4)) at t
  exact (by decide : 0 ∉ ({1, 2} : Set (Fin 4))) t
example : ¬∃ N : (path.induce middle.vertsᶜ).Subgraph, N.IsPerfectMatching := by
  intro h
  obtain ⟨P, p, le⟩ := (completion_iff_residual (Subgraph.IsMatching.subgraphOfAdj _)).mpr h
  have eq := middle_max.eq_of_le p.1 le
  have t := (eq ▸ p : middle.IsPerfectMatching).2 3
  exact (by decide : 3 ∉ ({1, 2} : Set (Fin 4))) t

-- C₆ has perfect matchings, but edges 01 and 34 leave nonadjacent vertices 2 and 5.
private abbrev hex := cycleGraph 6
private def consecutive : hex.Subgraph where
  verts := Set.univ
  Adj x y := hex.Adj x y ∧ x.val / 2 = y.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  edge_vert := fun _ => trivial
  adj_sub := And.left
example : consecutive.IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  change ∀ x : Fin 6, ∃! y, hex.Adj x y ∧ x.val / 2 = y.val / 2
  unfold ExistsUnique; decide +kernel

private def stuck := hex.subgraphOfAdj (show hex.Adj 0 1 from by decide) ⊔
  hex.subgraphOfAdj (show hex.Adj 3 4 from by decide)
private theorem stuck_matching : stuck.IsMatching := by
  apply (Subgraph.IsMatching.subgraphOfAdj _).sup (Subgraph.IsMatching.subgraphOfAdj _)
  rw [(Subgraph.IsMatching.subgraphOfAdj _).support_eq_verts,
    (Subgraph.IsMatching.subgraphOfAdj _).support_eq_verts]
  apply Set.disjoint_left.mpr
  change ∀ ⦃x : Fin 6⦄, x ∈ ({0, 1} : Set _) → x ∉ ({3, 4} : Set _)
  decide +kernel
example : Maximal Subgraph.IsMatching stuck ∧ ¬stuck.IsPerfectMatching := by
  refine ⟨(maximal_iff_no_free_edge stuck_matching).mpr ?_, ?_⟩
  · change ∀ ⦃x y : Fin 6⦄, x ∉ ({0, 1} ∪ {3, 4} : Set _) →
      y ∉ ({0, 1} ∪ {3, 4} : Set _) → ¬hex.Adj x y
    decide +kernel
  · intro p; exact (by decide : 2 ∉ ({0, 1} ∪ {3, 4} : Set (Fin 6))) (p.2 2)
example : check hex 3 = false := by decide +kernel

-- All maximal matchings in K₃ cover two vertices, not all three. Equal size is not enough.
example (M : (⊤ : SimpleGraph (Fin 3)).Subgraph) (mx : Maximal Subgraph.IsMatching M) :
    M.verts.ncard = 2 := by
  classical
  have no := (maximal_iff_no_free_edge mx.1).mp mx
  have one : M.vertsᶜ.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr
    (fun a ha b hb => Classical.byContradiction (fun ne => no ha hb ne))
  obtain ⟨i, hi⟩ := mx.1.even_card
  have s := Set.ncard_eq_toFinset_card' M.verts
  have t := Set.ncard_add_ncard_compl M.verts
  simp only [Nat.card_fin] at t; omega
example : check (⊤ : SimpleGraph (Fin 3)) 0 = false := by decide +kernel

-- Two disjoint edges: the whole graph is already a matching and extends every submatching.
-- A one-root classification without connectedness would incorrectly reject it.
private def twoEdges : SimpleGraph (Bool × Bool) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩
private instance : DecidableRel twoEdges.Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))
example : Extends twoEdges ∧ check twoEdges (false, false) = false := by
  refine ⟨fun M _ => ⟨⊤, Subgraph.isPerfectMatching_iff.mpr ?_, le_top⟩, by decide +kernel⟩
  change ∀ x : Bool × Bool, ∃! y : Bool × Bool, twoEdges.Adj x y
  unfold ExistsUnique; decide +kernel

end RandomlyMatchableTest
