/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Surplus

/-!
# Two sides of a simple circuit

A circuit is described by its directed edges. This avoids choosing where to start listing
a cyclic boundary. We identify its left side by the orientation of its darts.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

open Region Finset

variable {V : Type*} {F : V → V → V → Prop} {c q : V → V → Prop} {x y z : V}

/-- A nonempty connected set of directed edges of the triangular map, without reversal,
with a unique predecessor and successor at each of its vertices. -/
structure Circuit (F : V → V → V → Prop) (c : V → V → Prop) : Prop where
  exists_edge : ∃ i j, c i j
  edge : ∀ ⦃i j⦄, c i j → Edge F i j
  asymm : ∀ ⦃i j⦄, c i j → ¬c j i
  next : ∀ ⦃i j k⦄, c i j → c i k → j = k
  prev : ∀ ⦃i j k⦄, c j i → c k i → j = k
  around : ∀ ⦃i j⦄, c i j → (∃ k, c k i) ∧ ∃ k, c j k
  conn : ∀ p : V → Prop, (∀ i j, c i j → (p i ↔ p j)) →
    ∀ i j k l, c i j → c k l → (p i ↔ p k)

/-- A region whose oriented boundary is precisely the given circuit. -/
structure Side (F : V → V → V → Prop) (c q : V → V → Prop) : Prop extends Region F q where
  loop : Circuit F c
  side : ∀ i j, Border F q i j ↔ c i j

/-- Reversing a circuit in a spherical triangular map gives another circuit. -/
theorem Circuit.flip (C : Circuit F c) (S : Sphere F) : Circuit F (fun i j => c j i) := by
  obtain ⟨x, y, h⟩ := C.exists_edge
  refine ⟨⟨y, x, h⟩, fun _ _ e => S.rev (C.edge e), fun _ _ e => C.asymm e,
    fun _ _ _ e f => C.prev e f, fun _ _ _ e f => C.next e f,
    fun _ _ e => ⟨(C.around e).2, (C.around e).1⟩, ?_⟩
  intro p hp i j k l e f
  exact (hp i j e).trans ((C.conn p (fun a b g => (hp b a g).symm) j i l k e f).trans
    (hp k l f).symm)

/-- The complement of a side has the reverse boundary. -/
theorem Side.flip (A : Side F c q) : Side F (fun i j => c j i) (fun i j => ¬q i j) := by
  refine ⟨⟨A.toSphere, fun _ _ _ f => not_congr (A.turn f)⟩, A.loop.flip A.toSphere, ?_⟩
  intro i j
  rw [← A.side]
  have rev : Edge F i j ↔ Edge F j i := ⟨fun e => A.rev e, fun e => A.rev e⟩
  grind only [Border]

/-- Either side of a circuit is a region with simple boundary. -/
theorem Side.simple (A : Side F c q) : SimpleSide F q := by
  obtain ⟨i, j, g⟩ := A.loop.exists_edge
  refine ⟨A.toRegion, ⟨⟨i, j, (A.side i j).mpr g⟩, ?_⟩, ?_⟩
  · intro p hp i j k l e f
    exact A.loop.conn p (fun a b h => hp a b ((A.side a b).mpr h)) i j k l
      ((A.side i j).mp e) ((A.side k l).mp f)
  · intro a b k h e
    exact A.loop.next ((A.side _ _).mp h) ((A.side _ _).mp e)

/-- In a spherical triangular map, a simple circuit separates its forward and reverse darts. -/
theorem Circuit.cut (C : Circuit F c) (S : Sphere F) : ∃ q, Side F c q := by
  let r (i j : V) := c i j ∨ c j i
  have loc (i : V) : ∃ p : V → Prop, (∀ j, c i j → p j) ∧ (∀ j, c j i → ¬p j) ∧
      ∀ j k, F i j k → ((p j ↔ p k) ↔ ¬r i k) := by
    by_cases h : ∃ j, c i j
    · obtain ⟨u, e⟩ := h
      obtain ⟨v, g⟩ := (C.around e).1
      have n : u ≠ v := by rintro rfl; exact C.asymm e g
      obtain ⟨p, pu, pv, hp⟩ := S.sector (C.edge e) (S.rev (C.edge g)) n
      refine ⟨p, fun j f => C.next e f ▸ pu, fun j f => C.prev g f ▸ pv, ?_⟩
      intro j k f
      rw [hp j k f]
      have := @C.next i k u
      have := @C.prev i k v
      unfold r
      grind
    · have h' (j : V) : ¬c j i := fun e => h (C.around e).2
      exact ⟨fun _ => False, fun j f => h ⟨j, f⟩, fun _ _ n => n,
        fun j k _ => by simp [r, h' k, show ¬c i k from fun g => h ⟨k, g⟩]⟩
  choose p hp using loc
  obtain ⟨a, b, ab⟩ := C.exists_edge
  obtain ⟨q, turn, cross, link, start⟩ := S.patch a r p (fun _ _ => or_comm)
    (fun i j k f => (hp i).2.2 j k f)
  let P (i : V) := ∀ j, c i j → q i j
  have eq (i j : V) (e : c i j) : P i ↔ q i j :=
    ⟨fun h => h j e, fun h k g => C.next e g ▸ h⟩
  have step (i j : V) (e : c i j) : P i ↔ P j := by
    obtain ⟨k, g⟩ := (C.around e).2
    rw [eq i j e, eq j k g]
    have h₁ := mt (cross (C.edge e)).mp (not_not.mpr (show r i j from .inl e))
    have h₂ := link j i k
    have := (hp j).2.1 i e
    have := (hp j).1 k g
    grind
  have pos (i j : V) (e : c i j) : q i j :=
    (C.conn P step a b i j ab e).mp ((eq a b ab).mpr ((start b).mpr ((hp a).1 b ab))) j e
  refine ⟨q, ⟨S, fun _ _ _ f => turn f⟩, C, ?_⟩
  intro i j
  constructor
  · rintro ⟨g, h, n⟩
    have m := cross g
    have := pos j i
    unfold r at m
    grind
  · intro e
    have qe := pos i j e
    exact ⟨C.edge e, qe, fun hj => (cross (C.edge e)).mp (iff_of_true qe hj) (.inl e)⟩

/-- Away from the circuit, face labels agree throughout a link. -/
theorem Side.same (A : Side F c q) (n : ¬ ∃ j, c x j) (e : Edge F x y) (f : Edge F x z) :
    q x y ↔ q x z := by
  have go {i j : V} (ei : Edge F x i) (ej : Edge F x j) (hi : q x i) : q x j := by
    refine A.toSphere.back (P := q x) ej ei hi fun a b g _ hb => ?_
    have h : q b x := by
      by_contra m
      exact n ⟨b, (A.side x b).mp ⟨A.rev ⟨a, A.rot (A.rot g)⟩, hb, m⟩⟩
    exact (A.turn g).mpr ((A.turn (A.rot g)).mpr h)
  exact ⟨go e f, go f e⟩

open Classical in
/-- On one side of a simple circuit in a finite spherical triangular map with `Weights`,
the sum of one minus the sector weight over the boundary darts is minus two if the side
contains the exterior face, and two otherwise. -/
theorem Side.total [Fintype V] [LinearOrder V] (A : Side F c q)
    {d : V → V → ℤ} {o p r : V} (W : Weights F d o p r) :
    (∑ t ∈ border F q, (1 - weight F d q t.1)) = if q o p then -2 else 2 := by
  have h := A.simple.surplus W
  have k := A.flip.simple.surplus W
  rw [A.simple.sum_start (fun i => 1 - weight F d q i)] at h ⊢
  rw [A.flip.simple.sum_start (fun i => 1 - weight F d (fun u v => ¬q u v) i)] at k
  have eq : (fun i => ∃ j, Border F (fun u v => ¬q u v) i j) =
      (fun i => ∃ j, Border F q i j) := by
    funext i
    apply propext
    simp only [A.flip.side, A.side]
    exact ⟨fun ⟨j, e⟩ => (A.loop.around e).2, fun ⟨j, e⟩ => (A.loop.around e).1⟩
  have m : (univ.filter fun i => ∃ j, Border F (fun u v => ¬ q u v) i j) =
      (univ.filter fun i => ∃ j, Border F q i j) := by ext; simp only [mem_filter]; rw [congrFun eq]
  rw [m] at k
  have neg : (∑ i ∈ univ.filter (fun i => ∃ j, Border F q i j),
      (1 - weight F d (fun u v => ¬ q u v) i)) =
      -(∑ i ∈ univ.filter (fun i => ∃ j, Border F q i j), (1 - weight F d q i)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨j, e⟩ := (mem_filter.mp hi).2
    have := W.split q (show i ∈ support F from ⟨j, e.1⟩)
    omega
  rw [neg] at k
  by_cases u : q o p <;> simp [u] at h k ⊢ <;> omega

end SimpleGraph.UpwardFaces
