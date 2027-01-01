/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Frame
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP

/-!
# Reading a grid drawing on the numbered tree
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb

open Vertex

open StatMech.Lattice

/-- Grid coordinates. -/
abbrev Point := ℤ × ℤ

/-- Manhattan distance one. -/
def Step (p q : Point) : Prop :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1

/-- If `p` is one grid step from `q`, then `q` is one grid step from `p`. -/
theorem Step.symm {p q : Point} (h : Step p q) : Step q p := by
  unfold Step at *
  omega

/-- An injective placement of the valid names, preserving all parent edges. -/
structure Drawing (t : Table) where
  pos : Vertex → Point
  inj : ∀ {u v}, t.Valid u → t.Valid v → pos u = pos v → u = v
  step : ∀ {v}, t.Valid v → v ≠ bar 0 → Step (pos v) (pos (t.parent v))

namespace Table

variable (t : Table)

private theorem vertex_of_label (k : ℕ) (hk : k < 1 + t.size) :
    ∃ v, t.Valid v ∧ t.label v = k := by
  by_cases h : k = 0
  · exact ⟨bar 0, by simp [Valid], h.symm⟩
  have hm : k ∈ t.children.map t.label := by rw [labels, List.mem_range'_1]; omega
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
  exact ⟨v, ((t.mem_children _).mp hv).1, rfl⟩

private theorem edge_bounds {e : ℕ × ℕ} (h : e ∈ t.tree.2) :
    e.2 < e.1 ∧ e.1 < 1 + t.size := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  exact ⟨t.parent_lt hv, t.label_lt ((t.mem_children _).mp hv).1⟩

private theorem adj_of_mem {x y : Fin t.tree.1} (h : (x.val, y.val) ∈ t.tree.2) :
    (Graph t.tree).Adj x y := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun he => (t.edge_bounds h).1.ne (congrArg Fin.val he.symm), Or.inl h⟩

private theorem connected : (Graph t.tree).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by simp [tree]⟩, ?_⟩
  rintro ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k = 0
    · subst k
      exact .refl _
    obtain ⟨v, hv, rfl⟩ := t.vertex_of_label k hk
    have hm := (t.mem_children v).mpr ⟨hv, fun he => h (by rw [he]; rfl)⟩
    have hp := t.parent_lt hm
    apply (ih _ hp (hp.trans hk)).trans
    exact (t.adj_of_mem (List.mem_map_of_mem hm)).symm.reachable

/-- The instance for any literal table is a simple tree with valid edge endpoints.
The edge count follows from `TreeMinorContainment.card_edgeSet_edgeGraph`. -/
theorem wellFormed : WellFormed t.tree := by
  have hd : t.tree.2.Nodup := by
    apply List.Nodup.of_map Prod.fst
    change ((t.children.map _).map Prod.fst).Nodup
    rw [List.map_map]
    change (t.children.map t.label).Nodup
    rw [labels]
    exact List.nodup_range' _
  have he : ∀ e ∈ t.tree.2, e.1 < t.tree.1 ∧ e.2 < t.tree.1 ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ t.tree.2 := by
    intro e hm
    obtain ⟨h, h'⟩ := t.edge_bounds hm
    exact ⟨h', h.trans h', h.ne', fun hr => h.not_ge (t.edge_bounds hr).1.le⟩
  refine ⟨⟨hd, he⟩, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨t.connected, ?_⟩⟩
  have hlen : t.tree.2.length = t.size := by
    simpa [tree] using congrArg List.length t.labels
  rw [Nat.card_fin, Graph, TreeMinorContainment.card_edgeSet_edgeGraph hd he, hlen]
  exact Nat.add_comm _ _

/-- An embedding of the numbered graph gives coordinates for the valid names. -/
theorem drawing (hf : UnitLengthTreeGridEmbeddingFeasible t.tree) : Nonempty (Drawing t) := by
  classical
  obtain ⟨f⟩ := hf
  let num (v : Vertex) : Fin t.tree.1 :=
    if h : t.Valid v then ⟨t.label v, t.label_lt h⟩ else ⟨0, by simp [tree]⟩
  have hn {v : Vertex} (hv : t.Valid v) : (num v).val = t.label v := by simp [num, hv]
  refine ⟨fun v => (f.toHom (num v) 0, f.toHom (num v) 1), ?_, ?_⟩
  · intro u v hu hv he
    have eq : f.toHom (num u) = f.toHom (num v) := by
      funext i
      revert i
      rw [Fin.forall_fin_two]
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    exact t.label_inj hu hv (by rw [← hn hu, ← hn hv, f.injective eq])
  · intro v hv hne
    have hm := (t.mem_children v).mpr ⟨hv, hne⟩
    have ha : (Graph t.tree).Adj (num v) (num (t.parent v)) := by
      apply t.adj_of_mem
      rw [hn hv, hn (t.parent_valid hv)]
      exact List.mem_map_of_mem hm
    have he := f.toHom.map_adj ha
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at he
    exact he

/-- An injective unit-step drawing realizes the required subgraph containment. -/
theorem feasible (d : Drawing t) : UnitLengthTreeGridEmbeddingFeasible t.tree := by
  choose v hv he using fun i : Fin t.tree.1 => t.vertex_of_label i.val i.isLt
  let f (i : Fin t.tree.1) : Site 2 := ![(d.pos (v i)).1, (d.pos (v i)).2]
  have hi : Function.Injective f := by
    intro i j hij
    have h := d.inj (hv i) (hv j) (Prod.ext (congrFun hij 0) (congrFun hij 1))
    exact Fin.ext (by rw [← he i, ← he j, h])
  have ha {i j : Fin t.tree.1} (hm : (i.val, j.val) ∈ t.tree.2) :
      (hypercubicLattice 2).Adj (f i) (f j) := by
    obtain ⟨w, hw, eq⟩ := List.mem_map.mp hm
    obtain ⟨hw, hn⟩ := (t.mem_children w).mp hw
    have ei := t.label_inj (hv i) hw ((he i).trans (congrArg Prod.fst eq).symm)
    have ej := t.label_inj (hv j) (t.parent_valid hw) ((he j).trans (congrArg Prod.snd eq).symm)
    rw [hypercubicLattice_adj, Fin.sum_univ_two]
    change Step (d.pos (v i)) (d.pos (v j))
    rw [ei, ej]
    exact d.step hw hn
  refine SimpleGraph.Copy.isContained ⟨⟨f, ?_⟩, hi⟩
  intro i j h
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  exact h.2.elim (fun e => ha e) fun e => (ha e).symm

end Table
end MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb
