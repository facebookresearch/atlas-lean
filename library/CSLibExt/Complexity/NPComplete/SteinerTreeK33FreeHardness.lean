/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetK33FreeDefs
public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFourHardness
import CSLibExt.Complexity.NPComplete.SteinerTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.SimpleGraph.PlanarK33
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Sigma

/-!
# SAT reduces to unit-weight Steiner tree on K₃,₃-free graphs

Subdivide each edge of a planar connected vertex cover instance once and make all the
new vertices terminals. Walks between original vertices compress to walks of the original
graph. This both recovers connectivity of the cover and rules out a subdivision of K₃,₃.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeK33Free

open SimpleGraph
open SteinerTree (SteinerTreeInstance SteinerTreeFeasible Edge)
open DominatingSetK33Free (HasK33Subdivision)

@[expose] public section

/-- Well-formedness of an instance: a well-formed STEINER TREE IN GRAPHS instance in which every
edge has weight `1`, with at least one vertex and `K > 0`, whose graph has no subgraph homeomorphic
to `K₃,₃`. -/
def WellFormed (i : SteinerTreeInstance) : Prop :=
  SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧ 0 < i.1 ∧ 0 < i.2.2.2 ∧
    ¬ HasK33Subdivision (SteinerTree.Graph i i.2.1)

open Classical in
/-- STEINER TREE IN GRAPHS (unit weights) for K₃,₃-free graphs as a decision problem over
bitstrings. -/
noncomputable def steinerTreeK33FreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ SteinerTreeFeasible i)
  | none => false

end

section Walks

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}

-- Edges run between original and new vertices. The neighbors of a new vertex lie on one edge.
private structure Incidence (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop where
  inj : Function.Injective f
  sides : ∀ ⦃x y⦄, H.Adj x y → (x ∈ Set.range f ↔ y ∉ Set.range f)
  step : ∀ ⦃u v x⦄, H.Adj (f u) x → H.Adj (f v) x → u = v ∨ G.Adj u v
  two : ∀ x, x ∉ Set.range f → ∃ a b, ∀ y, H.Adj x y → y = a ∨ y = b

-- When the remaining walk starts at a new vertex, remember its preceding original vertex.
private theorem Incidence.compress (h : Incidence G H f) {u v : V} (p : H.Walk (f u) (f v)) :
    ∃ q : G.Walk u v, ∀ z ∈ q.support, f z ∈ p.support := by
  suffices aux : ∀ {x y} (w : H.Walk x y) (a : V), y = f v → x = f a ∨ H.Adj (f a) x →
      ∃ q : G.Walk a v, ∀ z ∈ q.support, z = a ∨ f z ∈ w.support by
    obtain ⟨q, hq⟩ := aux p u rfl (.inl rfl)
    exact ⟨q, fun z hz => (hq z hz).elim (fun e => e.symm ▸ p.start_mem_support) id⟩
  intro x y w
  induction w with
  | nil =>
    rintro a rfl (e | ha)
    · obtain rfl := h.inj e
      exact ⟨.nil, by simp⟩
    · exact ((h.sides ha).mp ⟨a, rfl⟩ ⟨v, rfl⟩).elim
  | @cons x y z xy w ih =>
    rintro a rfl (rfl | ha)
    · obtain ⟨q, hq⟩ := ih a rfl (.inr xy)
      exact ⟨q, fun b hb => (hq b hb).imp_right (List.mem_cons_of_mem _)⟩
    · obtain ⟨b, rfl⟩ := (h.sides xy.symm).mpr ((h.sides ha).mp ⟨a, rfl⟩)
      obtain ⟨q, hq⟩ := ih b rfl (.inl rfl)
      have hs : ∀ c ∈ q.support, f c ∈ w.support := fun c hc =>
        (hq c hc).elim (fun e => e.symm ▸ w.start_mem_support) id
      rcases h.step ha xy.symm with rfl | hab
      · exact ⟨q, fun c hc => .inr (List.mem_cons_of_mem _ (hs c hc))⟩
      · refine ⟨.cons hab q, fun c hc => ?_⟩
        exact (List.mem_cons.mp hc).imp_right fun hc => List.mem_cons_of_mem _ (hs c hc)

-- The three walks at a branch vertex supply three distinct neighbors.
private theorem Incidence.branch (h : Incidence G H f) {x : W} {b : Fin 3 → W}
    (hb : Function.Injective b) (hne : ∀ j, x ≠ b j) (p : ∀ j, H.Walk x (b j))
    (meet : ∀ j k, j ≠ k → ∀ y ∈ (p j).support, y ∈ (p k).support → y = x ∨ y = b j) :
    x ∈ Set.range f := by
  by_contra hx
  obtain ⟨a, c, neighbors⟩ := h.two x hx
  choose y hy adj using fun j => adj_of_mem_walk_support (p j)
    (Walk.not_nil_of_ne (hne j)) (p j).start_mem_support
  have inj : Function.Injective y := by
    intro j k e
    by_contra ne
    have hk : y j ∈ (p k).support := e.symm ▸ hy k
    exact ne (hb (((meet j k ne _ (hy j) hk).resolve_left (adj j).ne.symm).symm.trans
      ((meet k j (Ne.symm ne) _ hk (hy j)).resolve_left (adj j).ne.symm)))
  have ne01 := inj.ne (by decide : (0 : Fin 3) ≠ 1)
  have ne02 := inj.ne (by decide : (0 : Fin 3) ≠ 2)
  have ne12 := inj.ne (by decide : (1 : Fin 3) ≠ 2)
  rcases neighbors _ (adj 0) with h₀ | h₀ <;> rcases neighbors _ (adj 1) with h₁ | h₁ <;>
    rcases neighbors _ (adj 2) with h₂ | h₂ <;> grind

private theorem Incidence.no_subdivision (h : Incidence G H f) (hp : G.IsPlanar) :
    ¬ HasK33Subdivision H := by
  rintro ⟨a, b, p, inj, -, meet⟩
  have ne (i j) : a i ≠ b j := fun e => Sum.inl_ne_inr (inj (a₁ := .inl i) (a₂ := .inr j) e)
  have ha (i) : a i ∈ Set.range f :=
    h.branch (inj.comp Sum.inr_injective) (ne i) (p i)
      fun j k hj => meet i j i k (fun e => hj (Prod.mk.inj e).2)
  have hb (j) : b j ∈ Set.range f := by
    refine h.branch (b := a) (inj.comp Sum.inl_injective) (fun i => (ne i j).symm)
      (fun i => (p i j).reverse) ?_
    simpa only [Walk.support_reverse, List.mem_reverse] using
      fun i k (hi : i ≠ k) y hy hz =>
        (meet i j k j (fun e => hi (Prod.mk.inj e).1) y hy hz).symm
  choose u hu using ha
  choose v hv using hb
  have eq : (fun i => f (u i)) = a := funext hu
  have eq' : (fun j => f (v j)) = b := funext hv
  subst a b
  choose q hq using fun i j => h.compress (p i j)
  have hbranch : Function.Injective (Sum.elim u v) := by
    intro x y e
    apply inj
    cases x <;> cases y <;> exact congrArg f e
  apply hp.not_subdivision_K33 hbranch q
  intro i j k l hne z hz hz'
  exact (meet i j k l hne _ (hq i j z hz) (hq k l z hz')).imp
    (fun e => h.inj e) (fun e => h.inj e)

end Walks

section Budget

open scoped Sym2

private def ends (e : Edge) := s(e.1, e.2.1)

variable {i : SteinerTreeInstance} {T : List Edge}

private theorem graph_adj {x y : Fin i.1} :
    (SteinerTree.Graph i T).Adj x y ↔ x ≠ y ∧ s(x.val, y.val) ∈ T.map ends := by
  simp only [SteinerTree.adj_iff, SteinerTree.joins, List.mem_map, ends, Sym2.eq_iff]

private theorem weight_eq_length (unit : ∀ e ∈ T, e.2.2 = 1) :
    (T.map fun e => e.2.2).sum = T.length := by
  rw [List.sum_eq_length_nsmul _ 1, List.length_map, smul_eq_mul, mul_one]
  intro w hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  exact unit e he

-- Each edge of a component determines an unordered pair in the list.
private theorem component_bound (c : (SteinerTree.Graph i T).ConnectedComponent) :
    c.supp.ncard ≤ T.length + 1 := by
  classical
  have hc := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  change Nat.card c.supp ≤ Nat.card c.toSimpleGraph.edgeSet + 1 at hc
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hc
  refine hc.trans (Nat.add_le_add_right ?_ _)
  let f : c.supp → ℕ := fun x => x.val.val
  have hf : Function.Injective f := Fin.val_injective.comp Subtype.val_injective
  have sub : Sym2.map f '' c.toSimpleGraph.edgeSet ⊆
      (↑(T.map ends).toFinset : Set (Sym2 ℕ)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact List.mem_toFinset.mpr (graph_adj.mp (induce_adj.mp
        ((c.toSimpleGraph.mem_edgeSet).mp he))).2
  have h := Set.ncard_le_ncard sub
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective hf), Set.ncard_coe_finset] at h
  simpa using h.trans (T.map ends).toFinset_card_le

-- A spanning tree on a small connected set containing the terminals gives a sublist
-- of the required cost. Keep precisely the triples whose endpoints form a tree edge.
private theorem feasible_of_connected (hw : SteinerTree.WellFormed i)
    (unit : ∀ e ∈ i.2.1, e.2.2 = 1) (s : Finset (Fin i.1))
    (size : s.card ≤ i.2.2.2 + 1) (term : ∀ v : Fin i.1, v.val ∈ i.2.2.1 → v ∈ s)
    (hc : ((SteinerTree.Graph i i.2.1).induce (s : Set (Fin i.1))).Connected) :
    SteinerTreeFeasible i := by
  classical
  obtain ⟨tree, hle, ht⟩ := hc.exists_isTree_le
  let f : ↥(s : Set (Fin i.1)) → ℕ := fun x => x.val.val
  let E := Sym2.map f '' tree.edgeSet
  let T := i.2.1.filter fun e => decide (ends e ∈ E)
  have sub : T.Sublist i.2.1 := List.filter_sublist
  have keep (e) : e ∈ T ↔ e ∈ i.2.1 ∧ ends e ∈ E := by simp [T]
  refine ⟨T, sub, ?_, hw.2.2.2.2, ?_⟩
  · rw [weight_eq_length fun e he => unit e (sub.subset he)]
    have nd : (T.map ends).Nodup := (hw.1.sublist sub).map_on fun e he d hd h =>
      hw.2.2.1 e (sub.subset he) d (sub.subset hd) (Sym2.eq_iff.mp h)
    have hsub : (↑(T.map ends).toFinset : Set (Sym2 ℕ)) ⊆ E := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact ((keep d).mp hd).2
    have h := (Set.ncard_le_ncard hsub ((Set.toFinite tree.edgeSet).image _)).trans
      (Set.ncard_image_le (f := Sym2.map f) (s := tree.edgeSet))
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup nd, List.length_map] at h
    have hcard := ht.ncard_edgeSet_add_one
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hcard
    omega
  · have adj : ∀ ⦃x y⦄, tree.Adj x y → (SteinerTree.Graph i T).Adj x.val y.val := by
      intro x y h
      obtain ⟨hne, he⟩ := graph_adj.mp (induce_adj.mp (hle h))
      obtain ⟨e, he, eq⟩ := List.mem_map.mp he
      refine graph_adj.mpr ⟨hne, List.mem_map.mpr ⟨e, (keep e).mpr ⟨he, ?_⟩, eq⟩⟩
      exact ⟨s(x, y), (tree.mem_edgeSet).mpr h, eq.symm⟩
    let g : tree →g SteinerTree.Graph i T := ⟨Subtype.val, fun h => adj h⟩
    intro a ha h₁ b hb h₂
    exact (ht.connected.preconnected ⟨⟨a, h₁⟩, term _ ha⟩ ⟨⟨b, h₂⟩, term _ hb⟩).map g

end Budget

section Construction

open ConnectedVertexCoverPlanarMaxDegreeFour
  (ConnectedVertexCoverPlanarMaxDegreeFourInstance ConnectedVertexCoverPlanarMaxDegreeFourFeasible)

private abbrev Input := ConnectedVertexCoverPlanarMaxDegreeFourInstance

-- Each listed edge gets its own terminal, adjacent just to the two endpoints.
private def links (n : ℕ) (p : (ℕ × ℕ) × ℕ) : List Edge :=
  [(p.1.1, n + p.2, 1), (p.1.2, n + p.2, 1)]

private def output (i : Input) : SteinerTreeInstance :=
  (i.1 + i.2.1.length, i.2.1.zipIdx.flatMap (links i.1),
    i.2.1.zipIdx.map fun p => i.1 + p.2, i.2.1.length + i.2.2 - 1)

private abbrev Index (i : Input) := Fin i.2.1.length

private def old (i : Input) (v : Fin i.1) : Fin (output i).1 :=
  ⟨v.val, Nat.lt_add_right _ v.isLt⟩

private def mid (i : Input) (j : Index i) : Fin (output i).1 :=
  ⟨i.1 + j.val, Nat.add_lt_add_left j.isLt _⟩

private abbrev network (i : Input) := SteinerTree.Graph (output i) (output i).2.1

private def touches (i : Input) (j : Index i) (u : ℕ) : Prop :=
  u = i.2.1[j.val].1 ∨ u = i.2.1[j.val].2

variable {i : Input}

private theorem old_inj : Function.Injective (old i) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val (output i).1) h)

private theorem mid_inj : Function.Injective (mid i) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem separate (u : Fin i.1) (j : Index i) : old i u ≠ mid i j :=
  fun e => (Nat.lt_add_right j.val u.isLt).ne (congrArg Fin.val e)

private theorem split_vertex (x : Fin (output i).1) :
    x ∈ Set.range (old i) ∨ x ∈ Set.range (mid i) := by
  by_cases h : x.val < i.1
  · exact .inl ⟨⟨_, h⟩, rfl⟩
  · have hx : x.val < i.1 + i.2.1.length := x.isLt
    exact .inr ⟨⟨x.val - i.1, by omega⟩, Fin.ext (Nat.add_sub_of_le (le_of_not_gt h))⟩

private theorem terminal {t : ℕ} :
    t ∈ (output i).2.2.1 ↔ ∃ j : Index i, (mid i j).val = t := by
  change t ∈ i.2.1.zipIdx.map (fun p => i.1 + p.2) ↔ _
  rw [List.mem_map, List.exists_mem_zipIdx']
  exact ⟨fun ⟨j, hj, e⟩ => ⟨⟨j, hj⟩, e⟩, fun ⟨j, e⟩ => ⟨j.val, j.isLt, e⟩⟩

private theorem mem_output {e : Edge} :
    e ∈ (output i).2.1 ↔ ∃ j : Index i, touches i j e.1 ∧ e.2.1 = (mid i j).val ∧
      e.2.2 = 1 := by
  change e ∈ i.2.1.zipIdx.flatMap (links i.1) ↔ _
  rw [List.mem_flatMap, List.exists_mem_zipIdx']
  rcases e with ⟨u, v, w⟩
  simp only [links, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, touches, mid,
    or_and_right]
  exact ⟨fun ⟨j, hj, e⟩ => ⟨⟨j, hj⟩, e⟩, fun ⟨j, e⟩ => ⟨j.val, j.isLt, e⟩⟩

private theorem source_adj {u v : Fin i.1} :
    (ConnectedVertexCoverPlanarMaxDegreeFour.Graph i).Adj u v ↔
      u ≠ v ∧ ∃ j : Index i, touches i j u.val ∧ touches i j v.val := by
  rw [ConnectedVertexCoverPlanarMaxDegreeFour.Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
  constructor
  · rintro ⟨ne, h | h⟩ <;> obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp h
    · exact ⟨ne, ⟨j, hj⟩, .inl (congrArg Prod.fst e.symm), .inr (congrArg Prod.snd e.symm)⟩
    · exact ⟨ne, ⟨j, hj⟩, .inr (congrArg Prod.snd e.symm), .inl (congrArg Prod.fst e.symm)⟩
  · rintro ⟨hne, j, hu, hv⟩
    refine ⟨hne, ?_⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (hne (Fin.ext (hu.trans hv.symm))).elim
    · exact .inl (List.mem_iff_getElem.mpr ⟨_, j.isLt, Prod.ext hu.symm hv.symm⟩)
    · exact .inr (List.mem_iff_getElem.mpr ⟨_, j.isLt, Prod.ext hv.symm hu.symm⟩)
    · exact (hne (Fin.ext (hu.trans hv.symm))).elim

variable (hw : ConnectedVertexCoverPlanarMaxDegreeFour.WellFormed i)

include hw in
private theorem touches_lt {j : Index i} {u : ℕ} (h : touches i j u) : u < i.1 := by
  obtain ⟨h₁, h₂, -⟩ := hw.1.2 _ (List.getElem_mem j.isLt)
  rcases h with rfl | rfl
  · exact h₁
  · exact h₂

include hw in
private theorem network_adj {x y : Fin (output i).1} :
    (network i).Adj x y ↔ ∃ (u : Fin i.1) (j : Index i), touches i j u.val ∧
      (x = old i u ∧ y = mid i j ∨ y = old i u ∧ x = mid i j) := by
  rw [graph_adj]
  constructor
  · rintro ⟨_, he⟩
    obtain ⟨e, he, eq⟩ := List.mem_map.mp he
    obtain ⟨j, hu, hv, -⟩ := mem_output.mp he
    refine ⟨⟨_, touches_lt hw hu⟩, j, hu, ?_⟩
    rcases Sym2.eq_iff.mp eq with ⟨ex, ey⟩ | ⟨ey, ex⟩
    · exact .inl ⟨Fin.ext ex.symm, Fin.ext (ey.symm.trans hv)⟩
    · exact .inr ⟨Fin.ext ey.symm, Fin.ext (ex.symm.trans hv)⟩
  · rintro ⟨u, j, hu, h⟩
    have he : (u.val, (mid i j).val, 1) ∈ (output i).2.1 :=
      mem_output.mpr ⟨j, hu, rfl, rfl⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨separate u j, List.mem_map.mpr ⟨_, he, rfl⟩⟩
    · exact ⟨(separate u j).symm, List.mem_map.mpr ⟨_, he, Sym2.eq_swap⟩⟩

include hw

private theorem endpoints (j : Index i) :
    ∃ a b : Fin i.1, a ≠ b ∧ ∀ u : Fin i.1, touches i j u.val ↔ u = a ∨ u = b := by
  obtain ⟨ha, hb, ne, -⟩ := hw.1.2 _ (List.getElem_mem j.isLt)
  exact ⟨⟨_, ha⟩, ⟨_, hb⟩, fun e => ne (congrArg Fin.val e), fun u => by
    simp only [touches, Fin.ext_iff]⟩

private theorem neighbor_mid {x : Fin (output i).1} {j : Index i}
    (h : (network i).Adj x (mid i j)) :
    ∃ u, x = old i u ∧ touches i j u.val := by
  obtain ⟨u, k, hu, ⟨e, eq⟩ | ⟨e, _⟩⟩ := (network_adj hw).mp h
  · exact ⟨u, e, mid_inj eq ▸ hu⟩
  · exact (separate u j e.symm).elim

private theorem incidence :
    Incidence (ConnectedVertexCoverPlanarMaxDegreeFour.Graph i) (network i) (old i) := by
  have notOld (j : Index i) : mid i j ∉ Set.range (old i) := by
    rintro ⟨u, e⟩
    exact separate u j e
  have sides : ∀ ⦃x y⦄, (network i).Adj x y →
      (x ∈ Set.range (old i) ↔ y ∉ Set.range (old i)) := by
    intro x y h
    obtain ⟨u, j, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (network_adj hw).mp h
    · exact iff_of_true ⟨u, rfl⟩ (notOld j)
    · exact iff_of_false (notOld j) fun h => h ⟨u, rfl⟩
  refine ⟨old_inj, sides, ?_, ?_⟩
  · intro u v x hu hv
    obtain ⟨j, rfl⟩ := (split_vertex x).resolve_left ((sides hu).mp ⟨u, rfl⟩)
    obtain ⟨a, ha, h₁⟩ := neighbor_mid hw hu
    obtain ⟨b, hb, h₂⟩ := neighbor_mid hw hv
    obtain rfl := old_inj ha
    obtain rfl := old_inj hb
    exact or_iff_not_imp_left.mpr fun ne => source_adj.mpr ⟨ne, j, h₁, h₂⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := (split_vertex x).resolve_left hx
    obtain ⟨a, b, _, hab⟩ := endpoints hw j
    refine ⟨old i a, old i b, fun y hy => ?_⟩
    obtain ⟨u, rfl, hu⟩ := neighbor_mid hw hy.symm
    exact ((hab u).mp hu).imp (congrArg _) (congrArg _)

private theorem wellFormed_output (hm : 2 ≤ i.2.1.length) : WellFormed (output i) := by
  have indices := List.nodup_zipIdx_map_snd i.2.1
  have unique : (output i).2.1.Nodup := by
    refine List.nodup_flatMap.mpr ⟨List.forall_mem_zipIdx'.mpr ?_, ?_⟩
    · intro j hj
      simp [links, (hw.1.2 _ (List.getElem_mem hj)).2.2.1]
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at indices
      refine indices.imp fun {a b} ne => List.disjoint_left.mpr ?_
      intro e ha hb
      have key (p) (h : e ∈ links i.1 p) : e.2.1 = i.1 + p.2 := by
        simp only [links, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl
      exact ne (Nat.add_left_cancel ((key a ha).symm.trans (key b hb)))
  have terms : (output i).2.2.1.Nodup := by
    simpa only [output, List.map_map, Function.comp_def] using
      indices.map (show Function.Injective (i.1 + ·) from fun _ _ e => Nat.add_left_cancel e)
  have valid : ∀ e ∈ (output i).2.1, e.1 < e.2.1 ∧ e.2.1 < (output i).1 ∧ e.2.2 = 1 := by
    intro e he
    obtain ⟨j, hu, hv, hw'⟩ := mem_output.mp he
    rw [hv]
    exact ⟨Nat.lt_add_right _ (touches_lt hw hu), (mid i j).isLt, hw'⟩
  refine ⟨⟨unique, ?_, ?_, terms, ?_⟩, fun e he => (valid e he).2.2, ?_, ?_,
    (incidence hw).no_subdivision hw.2.1⟩
  · intro e he
    obtain ⟨hlt, ht, heq⟩ := valid e he
    exact ⟨hlt.trans ht, ht, hlt.ne, heq.symm ▸ Nat.zero_lt_one⟩
  · rintro ⟨u, v, w⟩ he ⟨x, y, z⟩ hd h
    obtain ⟨h₁, _, e₁⟩ := valid _ he
    obtain ⟨h₂, _, e₂⟩ := valid _ hd
    simp only at h₁ h₂ e₁ e₂ h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e₁, e₂]
    · exact (lt_asymm h₁ h₂).elim
  · intro t ht
    obtain ⟨j, rfl⟩ := terminal.mp ht
    exact (mid i j).isLt
  · change 0 < i.1 + i.2.1.length
    omega
  · change 0 < i.2.1.length + i.2.2 - 1
    omega

-- Count the old vertices separately from the mandatory terminals.
private def selected (s : Finset (Fin i.1)) : Finset (Fin (output i).1) :=
  s.image (old i) ∪ Finset.univ.image (mid i)

omit hw in
private theorem card_selected (s : Finset (Fin i.1)) :
    (selected (i := i) s).card = s.card + i.2.1.length := by
  have disj : Disjoint (s.image (old i)) (Finset.univ.image (mid i)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, e⟩ := Finset.mem_image.mp hy
    exact separate u j e.symm
  rw [selected, Finset.card_union_of_disjoint disj, Finset.card_image_of_injective _ old_inj,
    Finset.card_image_of_injective _ mid_inj, Finset.card_univ, Fintype.card_fin]

omit hw in
private theorem mid_mem (s : Finset (Fin i.1)) (j : Index i) :
    mid i j ∈ selected (i := i) s :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

private theorem forward (hm : 2 ≤ i.2.1.length)
    (h : ConnectedVertexCoverPlanarMaxDegreeFourFeasible i) : SteinerTreeFeasible (output i) := by
  obtain ⟨s, size, cover, hc⟩ := h
  have valid := wellFormed_output hw hm
  refine feasible_of_connected valid.1 valid.2.1 (selected (i := i) s) ?_ ?_ ?_
  · rw [card_selected]
    change s.card + i.2.1.length ≤ i.2.1.length + i.2.2 - 1 + 1
    omega
  · intro t ht
    obtain ⟨j, hj⟩ := terminal.mp ht
    exact Fin.ext hj ▸ mid_mem s j
  let S := (s : Set (Fin i.1))
  let U := (selected (i := i) s : Set (Fin (output i).1))
  let f : S → U := fun u =>
    ⟨old i u.val, Finset.mem_union_left _ (Finset.mem_image_of_mem _ u.property)⟩
  let g : Index i → U := fun j => ⟨mid i j, mid_mem s j⟩
  let G := (ConnectedVertexCoverPlanarMaxDegreeFour.Graph i).induce S
  let H := (network i).induce U
  have link (u : S) (j : Index i) (hu : touches i j u.val.val) : H.Adj (f u) (g j) :=
    induce_adj.mpr ((network_adj hw).mpr ⟨u, j, hu, .inl ⟨rfl, rfl⟩⟩)
  -- An edge inside the cover lifts through its terminal.
  have lift (u v : S) : H.Reachable (f u) (f v) := by
    rw [reachable_iff_reflTransGen]
    refine Relation.ReflTransGen.lift' (r := G.Adj) f ?_ u v
      ((G.reachable_iff_reflTransGen u v).mp (hc.preconnected u v))
    intro a b hab
    obtain ⟨_, j, ha, hb⟩ := source_adj.mp (induce_adj.mp hab)
    exact (H.reachable_iff_reflTransGen _ _).mp
      ((link a j ha).reachable.trans (link b j hb).symm.reachable)
  obtain ⟨r⟩ := hc.nonempty
  refine (connected_iff_exists_forall_reachable H).mpr ⟨f r, ?_⟩
  rintro ⟨x, hx⟩
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
    exact lift r ⟨u, hu⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a, b, ne, hab⟩ := endpoints hw j
    have ha := (hab a).mpr (.inl rfl)
    have hb := (hab b).mpr (.inr rfl)
    rcases cover (source_adj.mpr ⟨ne, j, ha, hb⟩) with h | h
    · exact (lift r ⟨a, h⟩).trans (link ⟨a, h⟩ j ha).reachable
    · exact (lift r ⟨b, h⟩).trans (link ⟨b, h⟩ j hb).reachable

private theorem backward (hm : 2 ≤ i.2.1.length) (h : SteinerTreeFeasible (output i)) :
    ConnectedVertexCoverPlanarMaxDegreeFourFeasible i := by
  classical
  obtain ⟨T, sub, cost, _, joined⟩ := h
  let H := SteinerTree.Graph (output i) T
  have le : H ≤ network i := by
    intro x y hxy
    obtain ⟨hne, he⟩ := graph_adj.mp hxy
    exact graph_adj.mpr ⟨hne, (sub.map ends).subset he⟩
  let first : Index i := ⟨0, by omega⟩
  let second : Index i := ⟨1, by omega⟩
  let : Nontrivial (Index i) := ⟨first, second, by simp [first, second]⟩
  let root := mid i first
  have reach (j k : Index i) : H.Reachable (mid i j) (mid i k) :=
    joined _ (terminal.mpr ⟨j, rfl⟩) _ _ (terminal.mpr ⟨k, rfl⟩) _
  let s := Finset.univ.filter fun u => H.Reachable (old i u) root
  have mem (u : Fin i.1) : u ∈ s ↔ H.Reachable (old i u) root := by simp [s]
  -- A terminal has to use a link because it reaches a different terminal.
  have endpoint (j : Index i) : ∃ u ∈ s, touches i j u.val := by
    obtain ⟨k, ne⟩ := exists_ne j
    obtain ⟨x, hx⟩ := (reach k j).nonempty_neighborSet_right (mid_inj.ne ne)
    have hx : H.Adj (mid i j) x := hx
    obtain ⟨u, rfl, hu⟩ := neighbor_mid hw (le hx.symm)
    exact ⟨u, (mem u).mpr (hx.symm.reachable.trans (reach j first)), hu⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · let c := H.connectedComponentMk root
    have hsub : (selected (i := i) s : Set (Fin (output i).1)) ⊆ c.supp := by
      intro x hx
      apply ConnectedComponent.sound
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        exact (mem u).mp hu
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
        exact reach j first
    have bound := (Set.ncard_le_ncard hsub).trans (component_bound c)
    rw [Set.ncard_coe_finset, card_selected] at bound
    rw [weight_eq_length fun e he => (wellFormed_output hw hm).2.1 e (sub.subset he)] at cost
    change T.length ≤ i.2.1.length + i.2.2 - 1 at cost
    omega
  · intro u v h
    obtain ⟨ne, j, hu, hv⟩ := source_adj.mp h
    obtain ⟨w, hw', hwj⟩ := endpoint j
    obtain ⟨a, b, _, hab⟩ := endpoints hw j
    rw [hab] at hu hv hwj
    change u ∈ s ∨ v ∈ s
    grind
  · obtain ⟨r, hr, -⟩ := endpoint first
    refine (connected_iff _).mpr ⟨?_, ⟨⟨r, hr⟩⟩⟩
    intro u v
    have hu := (mem u).mp u.property
    obtain ⟨p⟩ := hu.trans ((mem v).mp v.property).symm
    obtain ⟨q, hq⟩ := (incidence hw).compress (p.mapLe le)
    have inside : ∀ z ∈ q.support, z ∈ (s : Set (Fin i.1)) := by
      intro z hz
      have hp := hq z hz
      rw [Walk.support_mapLe_eq_support] at hp
      exact (mem z).mpr ((Walk.reachable_of_mem_support hp p.start_mem_support).trans hu)
    exact (q.induce _ inside).reachable

end Construction

open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding

private theorem raw_output : PolyRaw output := by
  have n : PolyRaw (fun i : Input => i.1) := .fst
  have es : PolyRaw (fun i : Input => i.2.1) := PolyRaw.snd.comp .fst
  have k : PolyRaw (fun i : Input => i.2.2) := PolyRaw.snd.comp .snd
  have m : PolyRaw (fun i : Input => i.2.1.length) := es.comp .length
  have t : PolyRaw (fun p : Input × (ℕ × ℕ) × ℕ => p.1.1 + p.2.2) :=
    (PolyRaw.fst.comp n).natAdd (PolyRaw.snd.comp .snd)
  have e : PolyRaw (fun p : Input × (ℕ × ℕ) × ℕ => p.2.1) := PolyRaw.snd.comp .fst
  have wt := t.pair (.const (1 : ℕ))
  have hs : PolyRaw fun p : Input × (ℕ × ℕ) × ℕ => links p.1.1 p.2 := by
    unfold links
    exact ((e.comp .fst).pair wt).cons ((e.comp .snd).pair wt).singleton
  have ls :=
    PolyRaw.listFlatMapIdx (α := Input) (δ := ℕ × ℕ) (β := Edge) (f := fun i => links i.1) es hs
  have ts := PolyRaw.listMapIdx (α := Input) (δ := ℕ × ℕ) (β := ℕ)
    (f := fun i p => i.1 + p.2) es t
  unfold output
  exact (n.natAdd m).pair (ls.pair (ts.pair ((m.natAdd k).natSub (.const 1))))

/-- **SAT reduces to STEINER TREE IN GRAPHS (unit weights) for K₃,₃-free graphs.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND12], comment; Johnson (1985),
Table 1; de Figueiredo, de Melo, Sasaki and Silva (2022), Table 1. -/
public theorem satDec_polyManyOneRed_steinerTreeK33Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerTreeK33FreeDec := by
  obtain ⟨f, hf, h⟩ :=
    ConnectedVertexCoverPlanarMaxDegreeFour.exists_reduction_two_le_length
  refine ⟨fun w => bitEncode (output (f w)), (hf.comp raw_output.isPolyTime).comp
    KeyTheorems.PHCollapse.polyEncode, fun w => ?_⟩
  obtain ⟨hw, hm, he⟩ := h w
  have iff : SteinerTreeFeasible (output (f w)) ↔
      ConnectedVertexCoverPlanarMaxDegreeFour.ConnectedVertexCoverPlanarMaxDegreeFourFeasible
        (f w) := ⟨backward hw hm, forward hw hm⟩
  rw [Bool.eq_iff_iff, he, steinerTreeK33FreeDec, bitDecode_bitEncode]
  simp [wellFormed_output hw hm, iff]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeK33Free
