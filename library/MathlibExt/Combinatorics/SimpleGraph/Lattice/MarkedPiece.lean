/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.PortPaths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Cutting lattice paths at marked sites

Use entire pieces as labels rather than just their endpoint pairs. This distinguishes
parallel pieces. Each cut separates two sets of pieces, whose supports can meet only
at the cut site and whose edge sets are disjoint.
-/

@[expose] public section

namespace StatMech.Lattice

open SimpleGraph (Walk)

/-- A positive simple path between two marks with no other mark on it. -/
structure MarkedPiece (M : Finset (Site 2)) where
  src : Site 2
  dst : Site 2
  walk : (hypercubicLattice 2).Walk src dst
  path : walk.IsPath
  ne : src ≠ dst
  start : src ∈ M
  finish : dst ∈ M
  marks : ∀ z ∈ walk.support, z ∈ M → z = src ∨ z = dst

/-- A decomposition of a lattice walk into pieces, with its set of piece labels.
The walk itself records the order in which the pieces are traversed. -/
inductive PieceCut (M : Finset (Site 2)) : {x y : Site 2} → (hypercubicLattice 2).Walk x y →
    Set (MarkedPiece M) → Prop where
  | single (s : MarkedPiece M) : PieceCut M s.walk {s}
  | join {x y z : Site 2} {p : (hypercubicLattice 2).Walk x y}
      {q : (hypercubicLattice 2).Walk y z} {A B : Set (MarkedPiece M)}
      (mark : y ∈ M) (left : PieceCut M p A) (right : PieceCut M q B) :
      PieceCut M (p.append q) (A ∪ B)

variable {M : Finset (Site 2)} {A B : Set (MarkedPiece M)}
  {x y z : Site 2} {p : (hypercubicLattice 2).Walk x y} {q : (hypercubicLattice 2).Walk y z}

/-- Split at interior marks until there is none left. -/
theorem exists_pieceCut {x y : Site 2} {p : (hypercubicLattice 2).Walk x y}
    (hp : p.IsPath) (hx : x ∈ M) (hy : y ∈ M) (hne : x ≠ y) :
    ∃ A, PieceCut M p A := by
  classical
  by_cases hm : ∀ u ∈ p.support, u ∈ M → u = x ∨ u = y
  · exact ⟨_, .single ⟨x, y, p, hp, hne, hx, hy, hm⟩⟩
  push Not at hm
  obtain ⟨u, hu, hm, hux, huy⟩ := hm
  obtain ⟨A, hA⟩ := exists_pieceCut (hp.takeUntil hu) hx hm hux.symm
  obtain ⟨B, hB⟩ := exists_pieceCut (hp.dropUntil hu) hm hy huy
  exact ⟨A ∪ B, by simpa only [Walk.take_spec] using PieceCut.join hm hA hB⟩
termination_by p.length
decreasing_by
  · exact Walk.length_takeUntil_lt_length hu huy
  · exact Walk.length_dropUntil_lt_length hu hux

namespace PieceCut

/-- A piece uses only vertices and edges of the original walk. -/
theorem subset (h : PieceCut M p A) (s : MarkedPiece M) (hs : s ∈ A) :
    s.walk.support ⊆ p.support ∧ s.walk.edges ⊆ p.edges := by
  induction h with
  | single t =>
    obtain rfl := Set.mem_singleton_iff.mp hs
    exact ⟨List.Subset.refl _, List.Subset.refl _⟩
  | @join x y z p q A B _ _ _ ih₁ ih₂ =>
    rw [Walk.edges_append]
    rcases hs with hs | hs
    · obtain ⟨hv, he⟩ := ih₁ hs
      exact ⟨fun _ h' => Walk.support_subset_support_append_left p q (hv h'),
        fun _ h' => List.mem_append_left _ (he h')⟩
    · obtain ⟨hv, he⟩ := ih₂ hs
      exact ⟨fun _ h' => Walk.support_subset_support_append_right p q (hv h'),
        fun _ h' => List.mem_append_right _ (he h')⟩

/-- Distinct pieces cannot use the same edge, and any site shared by two distinct
pieces is marked. -/
def Separated (A : Set (MarkedPiece M)) : Prop :=
  ∀ s ∈ A, ∀ t ∈ A, s ≠ t → (∀ e ∈ s.walk.edges, e ∉ t.walk.edges) ∧
    ∀ u ∈ s.walk.support, u ∈ t.walk.support → u ∈ M

private lemma across (a : PieceCut M p A) (b : PieceCut M q B) (hp : (p.append q).IsPath)
    (s : MarkedPiece M) (hs : s ∈ A) (t : MarkedPiece M) (ht : t ∈ B) :
    (∀ e ∈ s.walk.edges, e ∉ t.walk.edges) ∧
    ∀ u ∈ s.walk.support, u ∈ t.walk.support → u = y := by
  obtain ⟨hv, he⟩ := a.subset s hs
  obtain ⟨hv', he'⟩ := b.subset t ht
  constructor
  · have hn := hp.isTrail.edges_nodup
    rw [Walk.edges_append, List.nodup_append] at hn
    exact fun e h₁ h₂ => hn.2.2 _ (he h₁) _ (he' h₂) rfl
  · intro u h₁ h₂
    by_contra hne
    exact hp.ne_of_mem_support_of_append hne (hv h₁) (hv' h₂) rfl

/-- The sets on the two sides of a cut in a path are disjoint. -/
theorem disjoint (a : PieceCut M p A) (b : PieceCut M q B) (hp : (p.append q).IsPath) :
    Disjoint A B := by
  refine Set.disjoint_left.mpr fun s hs ht => ?_
  have he := (across a b hp s hs s ht).1
  obtain ⟨e, he', _⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_of_ne s.ne)).mp s.walk.start_mem_support
  exact he e he' he'

theorem separated (h : PieceCut M p A) (hp : p.IsPath) : Separated A := by
  induction h with
  | single s => simp [Separated]
  | @join x y z p q A B hm a b ih₁ ih₂ =>
    intro s hs t ht hne
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact ih₁ hp.of_append_left _ hs _ ht hne
    · obtain ⟨he, hv⟩ := across a b hp s hs t ht
      exact ⟨he, fun u hu hu' => (hv u hu hu').symm ▸ hm⟩
    · obtain ⟨he, hv⟩ := across a b hp t ht s hs
      exact ⟨fun e he' he'' => he e he'' he', fun u hu hu' => (hv u hu' hu).symm ▸ hm⟩
    · exact ih₂ hp.of_append_right _ hs _ ht hne

/-- A label is the whole piece containing the given undirected edge. -/
noncomputable def label (A : Set (MarkedPiece M)) (e : Sym2 (Site 2)) : Option (MarkedPiece M) := by
  classical
  exact if h : ∃ s ∈ A, e ∈ s.walk.edges then some h.choose else none

variable {s : MarkedPiece M} {u : Site 2}

theorem Separated.label_eq (h : Separated A) {e : Sym2 (Site 2)} :
    label A e = some s ↔ s ∈ A ∧ e ∈ s.walk.edges := by
  unfold label
  split
  next hex =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact hex.choose_spec
    · rintro ⟨hs, he⟩
      by_contra hn
      exact (h _ hex.choose_spec.1 _ hs hn).1 _ hex.choose_spec.2 he
  next hn =>
    exact iff_of_false (by simp) fun ⟨hs, he⟩ => hn ⟨s, hs, he⟩

/-- Label both directions of an edge by its piece. -/
noncomputable def color (A : Set (MarkedPiece M)) (d : Dart) : Option (MarkedPiece M) :=
  label A s(d.tail, d.head)

theorem color_rev (A : Set (MarkedPiece M)) (d : Dart) : color A d.rev = color A d := by
  exact congrArg (label A) Sym2.eq_swap

private lemma incident_mem {l : List (MarkedPiece M)} (h : Separated A)
    (hi : IncidentPorts (color A) u l) (hs : s ∈ l) : s ∈ A ∧ u ∈ s.walk.support := by
  obtain ⟨t, _, ht, rfl⟩ := hi
  obtain ⟨d, hd, hc⟩ := List.mem_filterMap.mp hs
  obtain ⟨ha, he⟩ := h.label_eq.mp hc
  exact ⟨ha, (ht d).mp hd ▸ s.walk.fst_mem_support_of_mem_edges he⟩

/-- Each occurrence of a piece label corresponds to one of the piece's neighbors
at that site. -/
theorem Separated.count_incident [DecidableEq (MarkedPiece M)] {l : List (MarkedPiece M)}
    (h : Separated A) (hi : IncidentPorts (color A) u l) (hs : s ∈ A) :
    l.count s = (s.walk.toSubgraph.neighborSet u).ncard := by
  classical
  obtain ⟨t, hn, ht, rfl⟩ := hi
  let ds := t.filter fun d => color A d == some s
  have hd (d : Dart) : d ∈ ds ↔ d.tail = u ∧ s(d.tail, d.head) ∈ s.walk.edges := by
    simp only [ds, List.mem_filter, beq_iff_eq, ht, color, h.label_eq, hs, true_and]
  have hnd : (ds.map Dart.head).Nodup := (hn.filter _).map_on fun d hd' e he' eq =>
    Dart.ext (((hd d).mp hd').1.trans ((hd e).mp he').1.symm) eq
  have he : ((ds.map Dart.head).toFinset : Set (Site 2)) = s.walk.toSubgraph.neighborSet u := by
    ext v
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map, SimpleGraph.Subgraph.mem_neighborSet]
    constructor
    · rintro ⟨d, hmem, rfl⟩
      obtain ⟨he, ha⟩ := (hd d).mp hmem
      rw [← he, Walk.adj_toSubgraph_iff_mem_edges]
      exact ha
    · intro hadj
      refine ⟨⟨u, v, s.walk.toSubgraph.adj_sub hadj⟩, (hd _).mpr ⟨rfl, ?_⟩, rfl⟩
      exact Walk.adj_toSubgraph_iff_mem_edges.mp hadj
  rw [← he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map,
    List.count_filterMap, List.countP_eq_length_filter]

/-- An incident piece appears just once at a mark, and the mark is one of its ends. -/
theorem Separated.at_mark [DecidableEq (MarkedPiece M)] {l : List (MarkedPiece M)}
    (h : Separated A) (hi : IncidentPorts (color A) u l) (hu : u ∈ M) (hs : s ∈ A) :
    (l.count s = 1 ↔ u = s.src ∨ u = s.dst) ∧ (s ∈ l → u = s.src ∨ u = s.dst) := by
  have he : s ∈ l → u = s.src ∨ u = s.dst := fun hm =>
    s.marks u (incident_mem h hi hm).2 hu
  refine ⟨⟨fun hc => he (List.count_pos_iff.mp (by omega)), ?_⟩, he⟩
  rw [h.count_incident hi hs]
  have hn : ¬s.walk.Nil := Walk.not_nil_of_ne s.ne
  rintro (rfl | rfl)
  · rw [s.path.neighborSet_toSubgraph_startpoint hn, Set.ncard_singleton]
  · rw [s.path.neighborSet_toSubgraph_endpoint hn, Set.ncard_singleton]

/-- An unmarked site with a used port has precisely two ports with the same label. -/
theorem Separated.unmarked (h : Separated A) (u : Site 2) (hu : u ∉ M)
    (s : MarkedPiece M) (l : List (MarkedPiece M)) (hi : IncidentPorts (color A) u (s :: l)) :
    l = [s] := by
  classical
  obtain ⟨hs, hv⟩ := incident_mem h hi (List.mem_cons_self ..)
  have he (t) (ht : t ∈ l) : t = s := by
    obtain ⟨ha, hv'⟩ := incident_mem h hi (List.mem_cons_of_mem s ht)
    by_contra hn
    exact hu ((h t ha s hs hn).2 u hv' hv)
  obtain ⟨i, hiu, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have h₁ : i ≠ 0 := by
    rintro rfl
    rw [Walk.getVert_zero] at hiu
    exact hu (hiu ▸ s.start)
  have h₂ : i < s.walk.length := lt_of_le_of_ne hle (by
    intro eq
    rw [eq, Walk.getVert_length] at hiu
    exact hu (hiu ▸ s.finish))
  have hc := h.count_incident hi hs
  rw [← hiu, s.path.ncard_neighborSet_toSubgraph_internal_eq_two h₁ h₂,
    List.count_cons, beq_self_eq_true, ite_eq_left rfl] at hc
  have hf : l.filter (fun t => t == s) = l :=
    List.filter_eq_self.mpr fun t ht => beq_iff_eq.mpr (he t ht)
  rw [List.count_eq_length_filter, hf] at hc
  rcases l with _ | ⟨t, _ | ⟨v, vs⟩⟩
  · simp at hc
  · rw [he t (by simp)]
  · simp only [List.length_cons] at hc; omega

end PieceCut

end StatMech.Lattice
