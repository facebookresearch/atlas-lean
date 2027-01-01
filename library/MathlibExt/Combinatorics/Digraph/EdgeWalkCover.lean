/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.WalkCoverSafeSequences

/-!
# Edge sequences in walk covers

Subdivide a set `D` of directed edges, placing one new vertex on each. The cover obligation
and the sequence being tested can use different subsets of `D`. Each traversal visits the same
new vertex, so a subsequence test counts repeated traversals, including traversals of a loop.
`IsSTGraph.isEdgeSafe_iff` applies `IsSTGraph.isSafe_iff` to the subdivided graph, with the
same dominator trees and conventions as in `WalkCoverSafeSequences`: the shared vertex of an
extension occurs once at the join, and `domT` stays at the sink after reaching it.
-/

@[expose] public section

namespace Digraph

open scoped List
open Sum Relation

variable {V : Type*} {G : Digraph V} {D : Set (V × V)} {s t : V}

/-- For each pair `(a,b)` in `D`, remove the direct edge if present and insert a two-step
path through its own new vertex. The original vertices are tagged `inl` and the new ones `inr`.
For edge subdivision, take `D` to consist of edges of `G`. -/
def subdivideEdges (G : Digraph V) (D : Set (V × V)) : Digraph (V ⊕ D) where
  Adj
    | inl a, inl b => G.Adj a b ∧ (a, b) ∉ D
    | inl a, inr e => a = e.val.1
    | inr e, inl b => e.val.2 = b
    | inr _, inr _ => False

open scoped Classical in
private noncomputable def markTail (D : Set (V × V)) (a : V) : List V → List (V ⊕ D)
  | [] => []
  | b :: l =>
    let z := inl b :: markTail D b l
    if h : (a, b) ∈ D then inr ⟨(a, b), h⟩ :: z else z

private noncomputable def markWalk (D : Set (V × V)) : List V → List (V ⊕ D)
  | [] => []
  | a :: l => inl a :: markTail D a l

private theorem walk_step {a b : V} {l : List V} :
    G.IsWalkBetween a t (a :: b :: l) ↔ G.Adj a b ∧ G.IsWalkBetween b t (b :: l) := by
  simp [IsWalkBetween, List.isChain_cons_cons, and_assoc]

private theorem unmark_tail (hD : ∀ e ∈ D, G.Adj e.1 e.2) (a : V) (z : List (V ⊕ D))
    (hz : (G.subdivideEdges D).IsWalkBetween (inl a) (inl t) (inl a :: z)) :
    ∃ l, G.IsWalkBetween a t (a :: l) ∧ markTail D a l = z := by
  induction z using List.twoStepInduction generalizing a with
  | nil => exact ⟨[], by simpa [IsWalkBetween] using hz, rfl⟩
  | singleton x =>
    cases x with
    | inl b =>
      obtain ⟨⟨hab, hn⟩, hb⟩ := walk_step.mp hz
      exact ⟨[b], walk_step.mpr ⟨hab, by simpa [IsWalkBetween] using hb⟩,
        by simp [markTail, hn]⟩
    | inr e => simp [IsWalkBetween] at hz
  | cons_cons x y z ih ih' =>
    obtain ⟨hax, hx⟩ := walk_step.mp hz
    cases x with
    | inl b =>
      change G.Adj a b ∧ (a, b) ∉ D at hax
      obtain ⟨l, hl, he⟩ := ih' y b hx
      exact ⟨b :: l, walk_step.mpr ⟨hax.1, hl⟩, by simp [markTail, hax.2, he]⟩
    | inr e =>
      obtain ⟨hxy, hy⟩ := walk_step.mp hx
      cases y with
      | inr => exact False.elim hxy
      | inl b =>
        change a = e.val.1 at hax
        change e.val.2 = b at hxy
        subst a b
        obtain ⟨l, hl, he⟩ := ih _ hy
        exact ⟨e.val.2 :: l, walk_step.mpr ⟨hD e.val e.property, hl⟩,
          by simp [markTail, e.property, he]⟩

private theorem mark_walk {w : List V} (hw : G.IsWalkBetween s t w) :
    (G.subdivideEdges D).IsWalkBetween (inl s) (inl t) (markWalk D w) := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hw.2.1
  induction l generalizing s with
  | nil => simpa [markWalk, markTail, IsWalkBetween] using hw
  | cons b l ih =>
    obtain ⟨hsb, hb⟩ := walk_step.mp hw
    have hi := ih hb
    rw [markWalk] at hi
    rw [markWalk, markTail]
    split
    · exact walk_step.mpr ⟨rfl, walk_step.mpr ⟨rfl, hi⟩⟩
    · exact walk_step.mpr ⟨⟨hsb, by assumption⟩, hi⟩

private theorem skip_vertex (X : List D) (a : V) (z : List (V ⊕ D)) :
    X.map inr <+ inl a :: z ↔ X.map inr <+ z := by
  cases X <;> simp [List.cons_sublist_cons']

private theorem mark_sublist (X : List D) (w : List V) :
    X.map Subtype.val <+ w.zip w.tail ↔ X.map inr <+ markWalk D w := by
  cases w with
  | nil => simp [markWalk]
  | cons a l =>
    rw [markWalk, skip_vertex, List.tail_cons]
    induction l generalizing a X with
    | nil => simp [markTail]
    | cons b l ih =>
      rw [List.zip_cons_cons, markTail]
      by_cases h : (a, b) ∈ D
      · simp only [h, ↓reduceDIte]
        cases X with
        | nil => simp
        | cons e es =>
          simp only [List.map_cons, List.cons_sublist_cons', Sum.inr.injEq, Subtype.ext_iff,
            skip_vertex, reduceCtorEq, false_and, or_false]
          rw [← List.map_cons, ih, List.map_cons, ih]
      · simp only [h, ↓reduceDIte, skip_vertex]
        cases X with
        | nil => simp
        | cons e es =>
          have he : e.val ≠ (a, b) := fun he => h (he ▸ e.property)
          rw [List.map_cons, List.cons_sublist_cons', iff_false_intro he, false_and, or_false]
          exact ih (e :: es) b

/-- Subdividing any set of edges of an `s`-`t` graph preserves the unique source and sink
and reachability in both directions, including when an edge is a loop. -/
theorem IsSTGraph.subdivideEdges (hG : G.IsSTGraph s t) (hD : ∀ e ∈ D, G.Adj e.1 e.2) :
    (G.subdivideEdges D).IsSTGraph (inl s) (inl t) := by
  let H := G.subdivideEdges D
  have lift {a b : V} (h : ReflTransGen G.Adj a b) : ReflTransGen H.Adj (inl a) (inl b) := by
    obtain ⟨w, hw⟩ := reflTransGen_iff_exists_isWalkBetween.mp h
    exact reflTransGen_iff_exists_isWalkBetween.mpr ⟨_, mark_walk hw⟩
  have fromS (x : V ⊕ D) : ReflTransGen H.Adj (inl s) x := by
    cases x with
    | inl a => exact lift (hG.reaches_from_source a)
    | inr e => exact (lift (hG.reaches_from_source e.val.1)).tail rfl
  have toT (x : V ⊕ D) : ReflTransGen H.Adj x (inl t) := by
    cases x with
    | inl b => exact lift (hG.reaches_to_sink b)
    | inr e =>
      exact .head (show H.Adj (inr e) (inl e.val.2) from rfl) (lift (hG.reaches_to_sink e.val.2))
  refine ⟨?_, ?_, ?_, ?_, fromS, toT⟩
  · rintro (a | e) ha
    · exact hG.source a ha.1
    · exact hG.source e.val.1 ((show e.val.2 = s from ha) ▸ hD e.val e.property)
  · intro x hx
    rcases (fromS x).cases_tail with h | ⟨y, _, hy⟩
    · exact h
    · exact (hx y hy).elim
  · rintro (a | e) ha
    · exact hG.sink a ha.1
    · exact hG.sink e.val.2 ((show t = e.val.1 from ha) ▸ hD e.val e.property)
  · intro x hx
    rcases (toT x).cases_head with h | ⟨y, hy, _⟩
    · exact h
    · exact (hx y hy).elim

/-- In any digraph, a vertex required by a walk cover must be reachable from `s` and must
reach `t`. In particular, a requirement outside this intersection rules out every cover. -/
theorem IsWalkCover.reachable {C : Set V} {P : Set (List V)} (hP : G.IsWalkCover s t C P)
    {v : V} (hv : v ∈ C) : ReflTransGen G.Adj s v ∧ ReflTransGen G.Adj v t := by
  obtain ⟨w, hw, hvw⟩ := hP.2 v hv
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hvw
  obtain ⟨hc, hs, ht⟩ := hP.1 _ hw
  obtain ⟨hl, hr⟩ := List.isChain_split.mp hc
  rw [reflTransGen_iff_exists_isWalkBetween, reflTransGen_iff_exists_isWalkBetween]
  exact ⟨⟨l ++ [v], hl, by simpa only [List.head?_append, List.head?_cons] using hs,
    List.getLast?_concat⟩, ⟨v :: r, hr, rfl, by cases r <;> simpa using ht⟩⟩

/-- A set of `s`-`t` walks covering every directed edge in `C`. An edge must occur at
consecutive vertices of a walk, not merely as an ordered pair of vertices on it. -/
def IsEdgeWalkCover (G : Digraph V) (s t : V) (C : Set (V × V)) (P : Set (List V)) : Prop :=
  (∀ w ∈ P, G.IsWalkBetween s t w) ∧ ∀ e ∈ C, ∃ w ∈ P, e ∈ w.zip w.tail

/-- An edge sequence is safe for `C` if every `C`-edge walk cover contains a walk whose
successive edges include that sequence as a subsequence. Intended for sets admitting a cover. -/
def IsEdgeSafe (G : Digraph V) (s t : V) (C : Set (V × V)) (X : List (V × V)) : Prop :=
  ∀ P, G.IsEdgeWalkCover s t C P → ∃ w ∈ P, X <+ w.zip w.tail

private theorem mark_mem (e : D) (w : List V) :
    e.val ∈ w.zip w.tail ↔ inr e ∈ markWalk D w := by
  simpa using mark_sublist [e] w

/-- Subdivide the edges of `D` in an `s`-`t` graph. For any subset `C` of these edges, an
edge sequence `X` drawn from `D` is safe for `C` exactly when the corresponding sequence of
new vertices is safe for the new vertices of `C`. In particular, `D` can include queried
edges outside `C` without imposing extra coverage. Derived here. -/
theorem IsSTGraph.isEdgeSafe_iff_subdivide (hG : G.IsSTGraph s t)
    (hD : ∀ e ∈ D, G.Adj e.1 e.2) (C : Set D) (X : List D) :
    G.IsEdgeSafe s t (Subtype.val '' C) (X.map Subtype.val) ↔
      (G.subdivideEdges D).IsSafe (inl s) (inl t) (inr '' C) (X.map inr) := by
  let H := G.subdivideEdges D
  constructor
  · intro h
    have safe (Q) (hQ : H.IsWalkCover (inl s) (inl t) (inr '' C) Q) :
        ∃ z ∈ Q, X.map inr <+ z := by
      let P := {w | G.IsWalkBetween s t w ∧ markWalk D w ∈ Q}
      have hP : G.IsEdgeWalkCover s t (Subtype.val '' C) P := by
        refine ⟨fun _ hw => hw.1, ?_⟩
        rintro _ ⟨e, he, rfl⟩
        obtain ⟨z, hz, hez⟩ := hQ.2 (inr e) ⟨e, he, rfl⟩
        have hw := hQ.1 z hz
        obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.mp hw.2.1
        obtain ⟨l, hl, rfl⟩ := unmark_tail hD s u hw
        exact ⟨s :: l, ⟨hl, hz⟩, (mark_mem e _).mpr hez⟩
      obtain ⟨w, hw, hX⟩ := h P hP
      exact ⟨markWalk D w, hw.2, (mark_sublist X w).mp hX⟩
    refine ⟨?_, safe⟩
    obtain ⟨Q, hQ⟩ := (hG.subdivideEdges hD).exists_isWalkCover (inr '' C)
    obtain ⟨z, hz, hX⟩ := safe Q hQ
    have hc : z.IsChain (ReflTransGen H.Adj) :=
      (hQ.1 z hz).1.imp fun _ _ h => .single h
    apply (hc.sublist hX).imp
    intro a b hab
    obtain ⟨w, hw⟩ := reflTransGen_iff_exists_isWalkBetween.mp hab
    obtain ⟨p, hp, _⟩ := hw.exists_isPathBetween_sublist
    exact ⟨p, hp⟩
  · intro h P hP
    have hQ : H.IsWalkCover (inl s) (inl t) (inr '' C) (markWalk D '' P) := by
      constructor
      · rintro _ ⟨w, hw, rfl⟩
        exact mark_walk (hP.1 w hw)
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨w, hw, hew⟩ := hP.2 e.val ⟨e, he, rfl⟩
        exact ⟨markWalk D w, ⟨w, hw, rfl⟩, (mark_mem e w).mp hew⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hX⟩ := h.2 _ hQ
    exact ⟨w, hw, (mark_sublist X w).mpr hX⟩

/-- **Dominator characterization for edge sequences.** In an `s`-`t` graph, let `D` be a set
of edges containing the required edges `C` and the queried sequence `X`. Every cover of `C`
contains a walk traversing `X` in order exactly when the subdivision vertices of `X` form a
subsequence of the dominator extension of the subdivision vertex of some edge in `C`.

Source: F. Sena and A. I. Tomescu, *Fast and flexible flow decompositions in general graphs via
dominators*, arXiv:2511.19153 (2025), Section 2 (definitions) and Section 3 (Theorems 1 and 4,
Lemma 1) (not read; unverified). -/
theorem IsSTGraph.isEdgeSafe_iff (hG : G.IsSTGraph s t) (hD : ∀ e ∈ D, G.Adj e.1 e.2)
    (C : Set D) (X : List D) :
    G.IsEdgeSafe s t (Subtype.val '' C) (X.map Subtype.val) ↔
      ∃ e ∈ C, X.map inr <+ (G.subdivideEdges D).extension (inl s) (inl t) (inr e) := by
  rw [hG.isEdgeSafe_iff_subdivide hD, (hG.subdivideEdges hD).isSafe_iff,
    Set.exists_mem_image]

end Digraph
