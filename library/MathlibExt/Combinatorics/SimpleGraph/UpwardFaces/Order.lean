/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Contraction
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Max

/-!
# Directed triangular maps

The linear order orients each edge. Only the outer triangle may contain a source or sink.
We preserve this condition both when cutting along a triangle and when removing a vertex
with a unique predecessor or successor on the boundary.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

variable {V : Type*} {F : V → V → V → Prop} {q : V → V → Prop}
  {o p r a b c s v x y z : V}

/-- Vertices incident with an edge. -/
def support (F : V → V → V → Prop) : Set V := {x | ∃ y, Edge F x y}

/-- Every two different corners of a three-cycle are adjacent. -/
theorem Triangle.edge (t : Triangle F a b c) (S : Sphere F) (hx : Corner a b c x)
    (hy : Corner a b c y) (ne : x ≠ y) : Edge F x y := by
  have ab := t.ab
  have bc := t.bc
  have ca := t.ca
  have := S.rev ab
  have := S.rev bc
  have := S.rev ca
  grind only [Corner]

/-- A cut side with the original boundary orientation is strictly smaller when the
opposite triangle is not a face. -/
theorem Cut.smaller (C : Cut F a b c q) (S : Sphere F) (h : ¬ F a c b) :
    support (Cap F a b c q) ⊂ support F := by
  constructor
  · rintro x ⟨y, e⟩
    exact ⟨y, ((C.edge S).mp e).1⟩
  · obtain ⟨i, f⟩ := S.rev C.tri.ca
    have g := S.rot (S.rot f)
    have na := S.ne g
    have nc := (S.ne (S.rot f)).symm
    have nb : i ≠ b := by rintro rfl; contradiction
    have hi : ¬ Corner a b c i := by grind only [Corner]
    intro sub
    obtain ⟨j, e⟩ := sub (show i ∈ support F from ⟨a, c, g⟩)
    obtain ⟨ej, hj⟩ := (C.edge S).mp e
    have qia := C.same S hi ej ⟨c, g⟩ (hj.resolve_right (by grind only [Rim]))
    have qac := (C.turn g).mp qia
    exact ((C.cross C.tri.ca).mpr (.inr (.inr ⟨rfl, rfl⟩))).2 qac

/-- Any vertex used by both capped maps is on the cut. -/
theorem Cut.shared (C : Cut F a b c q) (S : Sphere F) (e : x ∈ support (Cap F a b c q))
    (f : x ∈ support (Cap F a c b (fun i j => ¬q i j))) : Corner a b c x := by
  obtain ⟨i, ei⟩ := e
  obtain ⟨j, ej⟩ := f
  obtain ⟨hi, qi⟩ := (C.edge S).mp ei
  obtain ⟨hj, qj⟩ := ((C.flip S).edge S).mp ej
  by_contra h
  exact (qj.resolve_right (by grind only [Rim, Corner]))
    (C.same S h hi hj (qi.resolve_right (by grind only [Rim, Corner])))

/-- An old neighbor is retained on the side of a vertex off the cut. -/
theorem Cut.retain (C : Cut F a b c q) (S : Sphere F) (h : ¬ Corner a b c x)
    (e : x ∈ support (Cap F a b c q)) (f : Edge F x y) : Edge (Cap F a b c q) x y := by
  obtain ⟨i, ei⟩ := e
  obtain ⟨hi, qi⟩ := (C.edge S).mp ei
  exact (C.edge S).mpr ⟨f, .inl (C.same S h hi f (qi.resolve_right (by grind only [Rim, Corner])))⟩

/-- The corner vertices of a face are active. -/
theorem Sphere.active (S : Sphere F) (f : F a b c) (h : Corner a b c x) : x ∈ support F := by
  rcases h with rfl | rfl | rfl
  · exact ⟨b, c, f⟩
  · exact ⟨c, a, S.rot f⟩
  · exact ⟨a, b, S.rot (S.rot f)⟩

variable [LinearOrder V]

/-- A spherical triangular map with outer face `(o,p,r)` and a lower and a higher
neighbor at every active vertex off that face. -/
structure Ordered (F : V → V → V → Prop) (o p r : V) : Prop extends Sphere F where
  outer : F o p r
  mixed : ∀ ⦃x⦄, x ∈ support F → ¬ Corner o p r x →
    (∃ y, Edge F x y ∧ y < x) ∧ ∃ z, Edge F x z ∧ x < z

/-- Every active vertex of a finite ordered map is between two outer vertices. -/
theorem Ordered.bounds [Finite V] (H : Ordered F o p r) (h : x ∈ support F) :
    (∃ i, Corner o p r i ∧ i ≤ x) ∧ ∃ j, Corner o p r j ∧ x ≤ j := by
  have fin := (support F).toFinite
  have mem := fin.mem_toFinset.mpr h
  obtain ⟨i, hi, lo⟩ := Finset.exists_min_image _ id ⟨x, mem⟩
  obtain ⟨j, hj, up⟩ := Finset.exists_max_image _ id ⟨x, mem⟩
  refine ⟨⟨i, ?_, lo x mem⟩, ⟨j, ?_, up x mem⟩⟩
  · by_contra hn
    obtain ⟨y, e, hy⟩ := (H.mixed (fin.mem_toFinset.mp hi) hn).1
    exact hy.not_ge (lo y (fin.mem_toFinset.mpr ⟨i, H.rev e⟩))
  · by_contra hn
    obtain ⟨y, e, hy⟩ := (H.mixed (fin.mem_toFinset.mp hj) hn).2
    exact hy.not_ge (up y (fin.mem_toFinset.mpr ⟨j, H.rev e⟩))

/-- On cutting away the old exterior, the new cap is the outer triangle. -/
theorem Cut.inside (C : Cut F a b c q) (H : Ordered F o p r) (ho : ¬q o p) :
    Ordered (Cap F a b c q) a c b := by
  have S := H.toSphere
  refine ⟨C.sphere S, .inr (.inl ⟨rfl, rfl, rfl⟩), ?_⟩
  intro x hx hn
  have n : ¬ Corner a b c x := by grind only [Corner]
  have out : ¬ Corner o p r x := by
    intro h
    have g : Cap F a c b (fun i j => ¬ q i j) o p r := .inl ⟨H.outer, ho⟩
    exact n (C.shared S hx (((C.flip S).sphere S).active g h))
  obtain ⟨i, ei⟩ := hx
  obtain ⟨⟨y, e, hy⟩, ⟨z, f, hz⟩⟩ := H.mixed ⟨i, ((C.edge S).mp ei).1⟩ out
  exact ⟨⟨y, C.retain S n ⟨i, ei⟩ e, hy⟩, ⟨z, C.retain S n ⟨i, ei⟩ f, hz⟩⟩

/-- The cut side containing the old exterior keeps both directions off its outer face. -/
theorem Cut.outside [Finite V] (C : Cut F a b c q) (H : Ordered F o p r) (ho : q o p) :
    Ordered (Cap F a b c q) o p r := by
  have S := H.toSphere
  have A := C.sphere S
  have B := (C.flip S).inside H (not_not.mpr ho)
  have g : Cap F a b c q a c b := .inr (.inl ⟨rfl, rfl, rfl⟩)
  have tr : Triangle (Cap F a b c q) a c b := ⟨⟨b, g⟩, ⟨a, A.rot g⟩, ⟨c, A.rot (A.rot g)⟩⟩
  refine ⟨A, .inl ⟨H.outer, ho⟩, ?_⟩
  intro x hx hn
  obtain ⟨i, ei⟩ := hx
  obtain ⟨⟨y, e, hy⟩, ⟨z, f, hz⟩⟩ := H.mixed ⟨i, ((C.edge S).mp ei).1⟩ hn
  by_cases h : Corner a b c x
  · have h' : Corner a c b x := by grind only [Corner]
    constructor
    · by_cases u : q x y
      · exact ⟨y, (C.edge S).mpr ⟨e, .inl u⟩, hy⟩
      obtain ⟨j, hj, le⟩ := (B.bounds ⟨x, B.rev (show Edge _ x y from
        ((C.flip S).edge S).mpr ⟨e, .inl u⟩)⟩).1
      have lt := lt_of_le_of_lt le hy
      exact ⟨j, tr.edge A h' (by grind only [Corner]) lt.ne', lt⟩
    · by_cases u : q x z
      · exact ⟨z, (C.edge S).mpr ⟨f, .inl u⟩, hz⟩
      obtain ⟨j, hj, le⟩ := (B.bounds ⟨x, B.rev (show Edge _ x z from
        ((C.flip S).edge S).mpr ⟨f, .inl u⟩)⟩).2
      have lt := lt_of_lt_of_le hz le
      exact ⟨j, tr.edge A h' (by grind only [Corner]) lt.ne, lt⟩
  · exact ⟨⟨y, C.retain S h ⟨i, ei⟩ e, hy⟩, ⟨z, C.retain S h ⟨i, ei⟩ f, hz⟩⟩

/-- An interior vertex `v` whose neighbors other than the outer vertex `s` all lie
strictly beyond `v` in the direction from `s` to `v`. -/
structure Tip (F : V → V → V → Prop) (o p r s v : V) : Prop where
  side : Corner o p r s
  inner : ¬ Corner o p r v
  edge : Edge F s v
  beyond : ∀ ⦃i⦄, Edge F v i → i ≠ s → (s < v ∧ v < i) ∨ (i < v ∧ v < s)

/-- A finite ordered map with an interior vertex has a tip. -/
theorem Ordered.tip [Finite V] (H : Ordered F o p r) (h : x ∈ support F)
    (hx : ¬ Corner o p r x) : ∃ s v, Tip F o p r s v := by
  let I := {i | i ∈ support F ∧ ¬ Corner o p r i}
  have fin := I.toFinite
  have mem := fin.mem_toFinset.mpr (show x ∈ I from ⟨h, hx⟩)
  obtain ⟨i, mi, lo⟩ := Finset.exists_min_image _ id ⟨x, mem⟩
  obtain ⟨j, mj, up⟩ := Finset.exists_max_image _ id ⟨x, mem⟩
  have ij : i ≤ j := lo j mj
  obtain ⟨hi, ni⟩ := fin.mem_toFinset.mp mi
  obtain ⟨hj, nj⟩ := fin.mem_toFinset.mp mj
  obtain ⟨s, es, hs⟩ := (H.mixed hi ni).1
  obtain ⟨t, et, ht⟩ := (H.mixed hj nj).2
  have left (u : V) (e : Edge F i u) (hu : u < i) : Corner o p r u := by
    by_contra hn
    exact hu.not_ge (lo u (fin.mem_toFinset.mpr ⟨⟨i, H.rev e⟩, hn⟩))
  have right (u : V) (e : Edge F j u) (hu : j < u) : Corner o p r u := by
    by_contra hn
    exact hu.not_ge (up u (fin.mem_toFinset.mpr ⟨⟨j, H.rev e⟩, hn⟩))
  have cs := left s es hs
  have ct := right t et ht
  by_cases h₂ : ∃ u, Edge F i u ∧ u < i ∧ u ≠ s
  · obtain ⟨u, eu, hu, ne⟩ := h₂
    have cu := left u eu hu
    refine ⟨t, j, ct, nj, H.rev et, ?_⟩
    intro k e nk
    have neq := H.ne e.choose_spec
    have ck := right k e
    grind only [Corner]
  · refine ⟨s, i, cs, ni, H.rev es, ?_⟩
    intro k e nk
    have neq := H.ne e.choose_spec
    have nlt : ¬k < i := fun h => h₂ ⟨k, e, h, nk⟩
    exact .inl ⟨hs, lt_of_le_of_ne (le_of_not_gt nlt) neq⟩

/-- Identify `v` with `s`, leaving the other vertices fixed. -/
def drop (s v x : V) := if x = v then s else x

/-- If every triangle through a tip edge in an ordered map occurs as a face in one
orientation, identifying the tip with its outer neighbor satisfies the contraction
conditions, including distinctness of the two opposite vertices. -/
theorem Tip.collapse (T : Tip F o p r s v) (H : Ordered F o p r)
    (h : ∀ i, Edge F s i → Edge F v i → F s v i ∨ F v s i) :
    ∃ a b, Collapse F (drop s v) s v a b := by
  have S := H.toSphere
  obtain ⟨a, ha⟩ := T.edge
  obtain ⟨b, hb⟩ := S.rev ⟨a, ha⟩
  have h₁ := T.inner
  have h₂ := T.side
  have c : a ≠ b := by
    rintro rfl
    have g := S.rot hb
    have no := S.ne H.outer
    have np := S.ne (S.rot H.outer)
    have nr := S.ne (S.rot (S.rot H.outer))
    have tri : Triangle F o p r := ⟨⟨r, H.outer⟩, ⟨o, S.rot H.outer⟩, ⟨p, S.rot (S.rot H.outer)⟩⟩
    have all (i : V) (hi : Corner o p r i) (ne : s ≠ i) := S.two ha g (tri.edge S h₂ hi ne)
    have h₃ := all o (.inl rfl)
    have h₄ := all p (.inr (.inl rfl))
    have h₅ := all r (.inr (.inr rfl))
    grind only [Corner]
  refine ⟨a, b, S, ha, hb, c, ?_, ?_⟩
  · intro i e f
    exact (h i e f).imp (fun g => S.unique g ha) (fun g => S.unique g hb)
  · intro i j
    unfold drop
    grind

/-- Contracting a tip preserves the order on every edge not itself contracted. -/
theorem Tip.lt (T : Tip F o p r s v) (S : Sphere F) (e : Edge F x y) (h : x < y)
    (ne : drop s v x ≠ drop s v y) : drop s v x < drop s v y := by
  unfold drop at ne ⊢
  by_cases hx : x = v
  · subst x
    have := T.beyond e (by grind)
    grind
  by_cases hy : y = v
  · subst y
    have := T.beyond (S.rev e) (by grind)
    grind
  simp [hx, hy, h]

/-- After contracting a tip with no extra common neighbors, the ordered map has the
same outer triangle and strictly smaller support. -/
theorem Tip.contract (T : Tip F o p r s v) (H : Ordered F o p r)
    (C : Collapse F (drop s v) s v a b) :
    Ordered (ImageFaces F (drop s v)) o p r ∧ support (ImageFaces F (drop s v)) ⊂ support F := by
  have S := H.toSphere
  have n := T.inner
  have side := T.side
  have no := S.ne H.outer
  have np := S.ne (S.rot H.outer)
  have nr := S.ne (S.rot (S.rot H.outer))
  have sub : support (ImageFaces F (drop s v)) ⊆ support F := by
    rintro _ ⟨_, _, _, _, _, i, j, k, f, rfl, rfl, rfl⟩
    by_cases e : i = v
    · simpa [drop, e] using S.active H.outer side
    · rw [show drop s v i = i by simp [drop, e]]; exact ⟨j, k, f⟩
  refine ⟨⟨C.imageSphere, ⟨no, np, nr, o, p, r, H.outer, ?_, ?_, ?_⟩, ?_⟩, sub, ?_⟩
  · unfold drop; grind only [Corner]
  · unfold drop; grind only [Corner]
  · unfold drop; grind only [Corner]
  · intro x hx hn
    obtain ⟨⟨y, e, hy⟩, ⟨z, f, hz⟩⟩ := H.mixed (sub hx) hn
    have xv : x ≠ v := by
      rintro rfl
      obtain ⟨_, _, _, _, _, i, _, _, _, eq, _⟩ := hx
      unfold drop at eq
      grind only [Corner]
    have eq : drop s v x = x := by simp [drop, xv]
    have ney : drop s v x ≠ drop s v y := by unfold drop; grind [Corner]
    have nez : drop s v x ≠ drop s v z := by unfold drop; grind [Corner]
    refine ⟨⟨drop s v y, ?_, ?_⟩, ⟨drop s v z, ?_, ?_⟩⟩
    · exact eq ▸ C.edge e ney
    · simpa only [eq] using T.lt S (S.rev e) hy ney.symm
    · exact eq ▸ C.edge f nez
    · simpa only [eq] using T.lt S f hz nez
  · intro hs
    obtain ⟨_, _, _, _, _, i, _, _, _, eq, _⟩ := hs (show v ∈ support F from ⟨s, S.rev T.edge⟩)
    unfold drop at eq
    grind only [Corner]

end SimpleGraph.UpwardFaces
