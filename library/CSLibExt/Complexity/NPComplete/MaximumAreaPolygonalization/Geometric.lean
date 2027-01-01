/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Platform
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface4

/-!
# Separation and angles after extending the west lead

Every edge other than the extended lead is an unchanged segment
of the compatible templates. The outer end of the extended segment
is a terminal and its inner end is a bend, so a corner and all its
neighbors retain their original coordinates.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Wires Lanes Tiles

variable {m k : ℕ} [NeZero m] [NeZero k] {b : List Bool}

/-- Undirected wiring adjacency after the cut for positive dimensions. -/
def adjacent (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :=
  ((wires m k b).wiring (openingAt m k b) (opening b _).toOpenAt).Adj
    (Medial.advance (diagram m k b))

/-- In positive dimensions the opened wiring and its sites satisfy
the finite board conditions. -/
theorem board (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :
    Board (draw table m k b) (entry m k b) (adjacent m k b) (terminal m k b) :=
  (placed m k b).board (opening b _).toOpenAt (point_inj m k b) (moves _)

private def extended (x : ℤ) (a c : Z) :=
  (a = (0, 0) ∧ c = (x + 10000, 0)) ∨ (c = (0, 0) ∧ a = (x + 10000, 0))

private def ordinaryEdge (l : Multiset Stamp) (x : ℤ) (a c : Z) :=
  Ink l (x, 1702500) a c ∧ a ≠ (x - 1000, 0) ∧ c ≠ (x - 1000, 0)

private theorem at_terminal {i : (wires m k b).Vertex}
    (h : adjacent m k b (terminal m k b) i) :
    pointAt m k b i = (baseX m k + 10000, 0) := by
  have ho : Paths.Opening (openingAt m k b) := opening b _
  have he := (Paths.incident_iff (σ := Medial.advance (diagram m k b)) ho.toOpenAt
    ho.internal (x := terminal m k b) (y := i)).mpr h
  rw [terminal, ho.root_incident, List.mem_singleton] at he
  subst i
  rw [unchanged ho.exit_ne]
  exact (lead (m := m) (k := k) b (baseX m k)).2

private theorem edge {i j : (wires m k b).Vertex} (h : adjacent m k b i j) :
    extended (baseX m k) (pointAt m k b i) (pointAt m k b j) ∨
      ordinaryEdge (chart (network m k b)) (baseX m k) (pointAt m k b i) (pointAt m k b j) := by
  by_cases hi : i = terminal m k b
  · subst i
    exact .inl (.inl ⟨at_root .., at_terminal h⟩)
  by_cases hj : j = terminal m k b
  · subst j
    exact .inl (.inr ⟨at_root .., at_terminal (Or.symm h)⟩)
  rw [unchanged hi, unchanged hj]
  have ho : Paths.Opening (openingAt m k b) := opening b _
  have ink := (weave m k b).edges (baseX m k, 1702500) (openingAt m k b) ho.toOpenAt
    ho.internal i j h
  have hn (y : (wires m k b).Vertex) (hy : y ≠ terminal m k b) :
      (wires m k b).atVertex y ≠ (baseX m k - 1000, 0) := by
    rw [← (lead (m := m) (k := k) b (baseX m k)).1]
    exact ((weave m k b).distinct _).ne hy
  exact .inr ⟨ink, hn i hi, hn j hj⟩

omit [NeZero m] [NeZero k] in
private theorem west {l : Multiset Stamp} {x : ℤ} {a c d e : Z}
    (hx : 10000 ≤ x) (hd : ∀ s ∈ l, district m k s)
    (h₁ : extended x a c) (h₂ : ordinaryEdge l x d e) (hs : Separate (a, c) (d, e)) :
    Disjoint (trace (a, c)) (trace (d, e)) := by
  have h := west_clear hx hd h₂.1 h₂.2.1 h₂.2.2
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h (Ne.symm hs.2.2.1) (Ne.symm hs.2.2.2)
  · rw [show trace ((x + 10000, 0), (0, 0)) = trace ((0, 0), (x + 10000, 0)) from
      segment_symm ℝ _ _]
    exact h (Ne.symm hs.1) (Ne.symm hs.2.1)

/-- In positive dimensions, two site edges with no shared endpoint have disjoint traces. -/
theorem clear (i j a c : (wires m k b).Vertex) (h : adjacent m k b i j) (h' : adjacent m k b a c)
    (hs : Separate ((entry m k b i).pos, (entry m k b j).pos)
      ((entry m k b a).pos, (entry m k b c).pos)) :
    Disjoint (trace ((entry m k b i).pos, (entry m k b j).pos))
      (trace ((entry m k b a).pos, (entry m k b c).pos)) := by
  simp only [(placed m k b).positions] at hs ⊢
  have hd := fun s => @chart_district m k b s
  rcases edge h with h | h <;> rcases edge h' with h' | h'
  · unfold extended at h h'
    simp only [Separate] at hs
    grind
  · exact west (baseX_lower m k) hd h h' hs
  · exact (west (baseX_lower m k) hd h' h ⟨hs.1.symm, hs.2.2.1.symm,
      hs.2.1.symm, hs.2.2.2.symm⟩).symm
  · exact (weave m k b).ok.apart h.1 h'.1 hs

private def near (i : (wires m k b).Vertex) :=
  (wires m k b).incident (Medial.advance (diagram m k b)) (openingAt m k b) i

private theorem entry_eq (i : (wires m k b).Vertex) :
    entry m k b i = record (pointAt m k b i) ((near i).map (pointAt m k b)) := rfl

private theorem corner_list (i : (wires m k b).Vertex) {a c : Z}
    (h : (entry m k b i).other = .corner a c) :
    ∃ j u v, near i = [j, u, v] ∧ pointAt m k b j = (entry m k b i).wire ∧
      pointAt m k b u = a ∧ pointAt m k b v = c := by
  rw [entry_eq] at h ⊢
  rcases he : near i with _ | ⟨j, _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩⟩ <;>
    simp only [he, List.map_nil, List.map_cons, record, Other.corner.injEq] at h <;>
    try contradiction
  exact ⟨j, u, v, rfl, rfl, h⟩

private theorem not_corner (i : (wires m k b).Vertex) (h : (near i).length ≤ 2) :
    (entry m k b i).other = .terminal ∨ ∃ z, (entry m k b i).other = .bend z := by
  rw [entry_eq]
  rcases he : near i with _ | ⟨j, _ | ⟨u, _ | ⟨v, l⟩⟩⟩ <;> simp [he, record] at h ⊢

private theorem unchanged_corner (i j u v : (wires m k b).Vertex)
    (he : near i = [j, u, v]) :
    outward (pointAt m k b i) (pointAt m k b u) (pointAt m k b v) (pointAt m k b j) ∧
      (near j).length ≤ 2 := by
  have ho : Paths.Opening (openingAt m k b) := opening b _
  have hr : near (terminal m k b) = [Paths.exit (openingAt m k b)] :=
    ho.root_incident _
  have hx : near (Paths.exit (openingAt m k b)) =
      [(wires m k b).advance (Paths.exit (openingAt m k b)), terminal m k b] :=
    ho.exit_incident _
  have hi : i ≠ terminal m k b := by
    rintro rfl
    simp [he] at hr
  have hn : terminal m k b ∉ near i := by
    intro h
    obtain rfl := (ho.root_mem _ i).mp h
    simp [he] at hx
  rw [he, List.mem_cons, List.mem_cons, List.mem_singleton] at hn
  push Not at hn
  rw [unchanged hi, unchanged (Ne.symm hn.2.1), unchanged (Ne.symm hn.2.2),
    unchanged (Ne.symm hn.1)]
  exact (weave m k b).corners (baseX m k, 1702500) (openingAt m k b) ho.toOpenAt
    ho.internal i j u v he

/-- In positive dimensions, if a vertex has a corner entry, the turn is positive and the
wire points strictly outside. Every vertex at the wire endpoint is a terminal or a bend. -/
theorem at_corner (i : (wires m k b).Vertex) (a c : Z)
    (h : (entry m k b i).other = .corner a c) :
    outward (entry m k b i).pos a c (entry m k b i).wire ∧
      ∀ j, (entry m k b i).wire = (entry m k b j).pos →
        (entry m k b j).other = .terminal ∨ ∃ z, (entry m k b j).other = .bend z := by
  obtain ⟨j, u, v, he, hj, rfl, rfl⟩ := corner_list i h
  obtain ⟨hout, hn⟩ := unchanged_corner i j u v he
  rw [← hj]
  refine ⟨by rw [(placed m k b).positions]; exact hout, ?_⟩
  intro y hy
  rw [(placed m k b).positions] at hy
  obtain rfl := point_inj m k b hy
  exact not_corner _ hn

/-- In positive dimensions, there exists a terminal vertex distinct from `terminal m k b`. -/
theorem second_terminal (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :
    ∃ t, t ≠ terminal m k b ∧ (entry m k b t).other = .terminal := by
  have ho : Paths.Opening (openingAt m k b) := opening b _
  refine ⟨openingAt m k b, ho.ne_root, ?_⟩
  rw [entry_eq, near, ho.cut_incident]
  rfl

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
