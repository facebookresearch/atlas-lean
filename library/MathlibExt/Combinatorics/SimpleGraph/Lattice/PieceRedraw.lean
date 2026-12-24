/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.MarkedPiece

/-!
# Reassembling a path after redrawing its pieces

The new path remembers exactly which marks it visits. Its remaining vertices and
all of its edges are private to the labels of the original pieces. These properties
are preserved when joining the two halves at a cut.
-/

@[expose] public section

namespace StatMech.Lattice

open SimpleGraph (Walk pathGraph)

variable {M : Finset (Site 2)} {A B D : Set (MarkedPiece M)} {N w h : ℕ}
  {g : PortGrid (MarkedPiece M)} {x y u v : Site 2}
  {p : (hypercubicLattice 2).Walk x y} {q : (hypercubicLattice 2).Walk u v}
  {i j k l : Fin N × Fin N} {r : (pathGraph N □ pathGraph N).Walk i j}
  {t : (pathGraph N □ pathGraph N).Walk k l}

/-- A path redrawn using the labels in `A`, with exactly the original marked sites. -/
structure Redraw (g : PortGrid (MarkedPiece M)) (p : (hypercubicLattice 2).Walk x y)
    (A : Set (MarkedPiece M)) (r : (pathGraph N □ pathGraph N).Walk i j) : Prop where
  path : r.IsPath
  edge : ∀ e ∈ r.edges, ∃ s ∈ A, e ∈ (g.wire s N).edgeSet
  old : ∀ z ∈ r.support, (∃ a ∈ p.support, g.mark z.1 z.2 = some a) ∨
    (g.mark z.1 z.2 = none ∧ ∃ s ∈ A, g.ports z = [s, s])
  new : ∀ a ∈ p.support, a ∈ M → ∃ z ∈ r.support, g.mark z.1 z.2 = some a

/-- Redrawings of disjoint sets of pieces share no edge. -/
theorem Redraw.no_common_edge (a : Redraw g p A r) (b : Redraw g q B t) (hd : Disjoint A B)
    (e : Sym2 (Fin N × Fin N)) (he : e ∈ r.edges) (he' : e ∈ t.edges) : False := by
  obtain ⟨s, hs, h₁⟩ := a.edge _ he
  obtain ⟨s', hs', h₂⟩ := b.edge _ he'
  have eq : s = s' := by
    revert h₁ h₂
    induction e using Sym2.ind with
    | _ a b =>
      intro h₁ h₂
      exact PortGrid.wire_label_unique ((SimpleGraph.mem_edgeSet _).mp h₁)
        ((SimpleGraph.mem_edgeSet _).mp h₂)
  exact Set.disjoint_left.mp hd hs (eq.symm ▸ hs')

/-- Every common point of redrawings of disjoint piece sets represents a common mark. -/
theorem Redraw.common (a : Redraw g p A r) (b : Redraw g q B t) (hd : Disjoint A B)
    {z : Fin N × Fin N} (hz : z ∈ r.support) (hz' : z ∈ t.support) :
    ∃ m ∈ p.support, m ∈ q.support ∧ g.mark z.1 z.2 = some m := by
  rcases a.old z hz with ⟨m, hm, he⟩ | ⟨he, s, hs, hp⟩ <;>
    rcases b.old z hz' with ⟨n, hn, hf⟩ | ⟨hf, s', hs', hq⟩
  · obtain rfl := Option.some.inj (he.symm.trans hf)
    exact ⟨m, hm, hn, he⟩
  · simp [he] at hf
  · simp [hf] at he
  · have eq := (List.cons.inj (hp.symm.trans hq)).1
    exact (Set.disjoint_left.mp hd hs (eq.symm ▸ hs')).elim

namespace PortGrid.Valid

variable {I : Site 2 → List (MarkedPiece M) → Prop}

theorem point_eq (hg : g.Valid I M (List.replicate w none) h)
    (hi : g.mark i.1 i.2 = some x) (hj : g.mark j.1 j.2 = some x) : i = j := by
  obtain ⟨h₁, h₂⟩ := hg.unique _ _ _ _ _ hi hj
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

theorem has_point (hg : g.Valid I M (List.replicate w none) h) (hw : w ≤ N) (hh : h ≤ N)
    (hx : x ∈ M) : ∃ z : Fin N × Fin N, g.mark z.1 z.2 = some x := by
  obtain ⟨a, b, hm⟩ := (hg.labels x).mp hx
  have hi : ¬ ((List.replicate w (none : Option (MarkedPiece M))).length ≤ a ∨ h ≤ b) :=
    fun h' => by rw [(hg.outside _ _ h').2.2] at hm; contradiction
  rw [List.length_replicate] at hi
  exact ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), hm⟩

private lemma marked_ports (hg : g.Valid I M (List.replicate w none) h)
    (hi : g.mark i.1 i.2 = some x) : I x (g.ports i) := by
  have hc := hg.cell i.1 i.2
  rw [hi] at hc
  exact hc

private lemma single (hg : g.Valid (IncidentPorts (PieceCut.color D)) M (List.replicate w none) h)
    (hw : w ≤ N) (hh : h ≤ N) (hd : PieceCut.Separated D) (s : MarkedPiece M) (hs : s ∈ D)
    (hi : g.mark i.1 i.2 = some s.src) (hj : g.mark j.1 j.2 = some s.dst) :
    ∃ r : (pathGraph N □ pathGraph N).Walk i j, Redraw g s.walk {s} r := by
  classical
  have hn : i ≠ j := by
    rintro rfl
    exact s.ne (Option.some.inj (hi.symm.trans hj))
  have hc := (hd.at_mark (hg.marked_ports hi) s.start hs).1.mpr (.inl rfl)
  have ho (z : Fin N × Fin N) (hz : z ≠ i) (hz' : z ≠ j) (hm : g.mark z.1 z.2 ≠ none) :
      s ∉ g.ports z := by
    cases he : g.mark z.1 z.2 with
    | none => exact (hm he).elim
    | some m =>
      have hu := (hg.labels m).mpr ⟨_, _, he⟩
      intro hmem
      rcases (hd.at_mark (hg.marked_ports he) hu hs).2 hmem with rfl | rfl
      · exact hz (hg.point_eq he hi)
      · exact hz' (hg.point_eq he hj)
  obtain ⟨r, hr, he, hm⟩ := PortGrid.path_of_ports hg hw hh s i j hn hc ho
  refine ⟨r, hr, fun e ha => ⟨s, rfl, he e ha⟩, ?_, ?_⟩
  · intro z hz
    by_cases h₁ : z = i
    · subst z; exact .inl ⟨_, s.walk.start_mem_support, hi⟩
    by_cases h₂ : z = j
    · subst z; exact .inl ⟨_, s.walk.end_mem_support, hj⟩
    exact .inr ⟨(hm z hz h₁ h₂).1, s, rfl, (hm z hz h₁ h₂).2⟩
  · intro m hv ha
    rcases s.marks _ hv ha with rfl | rfl
    · exact ⟨_, r.start_mem_support, hi⟩
    · exact ⟨_, r.end_mem_support, hj⟩

/-- Join the redrawn pieces in their original order, without revisiting a point. -/
theorem redraw (hg : g.Valid (IncidentPorts (PieceCut.color D)) M (List.replicate w none) h)
    (hw : w ≤ N) (hh : h ≤ N) (hd : PieceCut.Separated D)
    (cut : PieceCut M p A) (sub : A ⊆ D) (hp : p.IsPath)
    (hi : g.mark i.1 i.2 = some x) (hj : g.mark j.1 j.2 = some y) :
    ∃ r : (pathGraph N □ pathGraph N).Walk i j, Redraw g p A r := by
  induction cut generalizing i j with
  | single s => exact hg.single hw hh hd s (sub rfl) hi hj
  | @join x y z p q A B hm a b ih₁ ih₂ =>
    obtain ⟨k, hk⟩ := hg.has_point hw hh hm
    obtain ⟨r, hr⟩ := ih₁ (fun _ hs => sub (.inl hs)) hp.of_append_left hi hk
    obtain ⟨t, ht⟩ := ih₂ (fun _ hs => sub (.inr hs)) hp.of_append_right hk hj
    refine ⟨r.append t, ?_, ?_, ?_, ?_⟩
    · refine (Walk.isPath_append r t).mpr ⟨hr.path, ht.path.tail, List.disjoint_left.mpr ?_⟩
      intro v hv hv'
      obtain ⟨m, h₁, h₂, he⟩ := hr.common ht (a.disjoint b hp) hv (List.mem_of_mem_tail hv')
      have hmy : m = y := by_contra fun hne => hp.ne_of_mem_support_of_append hne h₁ h₂ rfl
      subst m
      have hn : k ∉ t.support.tail := List.nodup_cons.mp (by
        rw [Walk.cons_tail_support]; exact ht.path.support_nodup) |>.1
      exact hn (hg.point_eq he hk ▸ hv')
    · intro e he
      rw [Walk.edges_append, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨s, hs, ha⟩ := hr.edge _ he; exact ⟨s, .inl hs, ha⟩
      · obtain ⟨s, hs, hb⟩ := ht.edge _ he; exact ⟨s, .inr hs, hb⟩
    · intro v hv
      rcases (Walk.mem_support_append_iff _ _).mp hv with hv | hv
      · rcases hr.old _ hv with ⟨m, hm, he⟩ | ⟨hn, s, hs, he⟩
        · exact .inl ⟨m, Walk.support_subset_support_append_left p q hm, he⟩
        · exact .inr ⟨hn, s, .inl hs, he⟩
      · rcases ht.old _ hv with ⟨m, hm, he⟩ | ⟨hn, s, hs, he⟩
        · exact .inl ⟨m, Walk.support_subset_support_append_right p q hm, he⟩
        · exact .inr ⟨hn, s, .inr hs, he⟩
    · intro m hv hm
      rcases (Walk.mem_support_append_iff _ _).mp hv with hv | hv
      · obtain ⟨v, hu, he⟩ := hr.new _ hv hm
        exact ⟨v, Walk.support_subset_support_append_left r t hu, he⟩
      · obtain ⟨v, hu, he⟩ := ht.new _ hv hm
        exact ⟨v, Walk.support_subset_support_append_right r t hu, he⟩

end PortGrid.Valid

end StatMech.Lattice
