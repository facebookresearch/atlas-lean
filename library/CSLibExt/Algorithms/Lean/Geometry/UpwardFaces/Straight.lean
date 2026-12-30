/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.UpwardFaces.Insertion

/-!
# Straightening an ordered triangular map

Prescribe an oriented outer triangle and realize the edge inequalities and strictly positive
bounded faces simultaneously. Cutting an obstructing three-cycle first is essential: it
ensures that contracting a tip creates no parallel rays in the transferred fan.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

open Cslib.Algorithms.Lean.Geometry

variable {V : Type*} [LinearOrder V] {F : V → V → V → Prop} {q : V → V → Prop}
  {o p r a b c x y z : V} {f g : V → ℝ × ℝ}

omit [LinearOrder V] in
private theorem nonfacial (S : Sphere F) (h : ¬ F a b c) (e : F x y z) : ¬ Cyc a b c x y z := by
  have := S.rot e
  have := S.rot (S.rot e)
  grind only [Cyc]

private theorem single (H : Ordered F o p r) (B : Frame o p r g)
    (h : ∀ x ∈ support F, Corner o p r x) : Realizes F o p r g g := by
  have S := H.toSphere
  refine ⟨fun _ _ => rfl, fun x y e => B.rises (h x ⟨y, e⟩) (h y ⟨x, S.rev e⟩), ?_⟩
  intro x y z e n
  have hx := h x ⟨y, z, e⟩
  have hy := h y ⟨z, x, S.rot e⟩
  have hz := h z ⟨x, y, S.rot (S.rot e)⟩
  have := S.ne e
  have := S.ne (S.rot e)
  have := S.ne (S.rot (S.rot e))
  have rev : Cyc o r p x y z := by grind only [Corner, Cyc]
  have pos : 0 < planarTurn (g o) (g r) (g p) := by rw [turn_rev]; exact neg_pos.mpr B.neg
  have := turn_rot (g o) (g r) (g p)
  have := turn_rot (g r) (g p) (g o)
  grind only [Cyc]

private theorem join (C : Cut F a b c q) (S : Sphere F) (n : ¬ F a b c)
    (h : Cap F a b c q o p r) (d : Realizes (Cap F a b c q) o p r g f)
    {u : V → ℝ × ℝ} (e : Realizes (Cap F a c b (fun i j => ¬q i j)) a b c f u) :
    ∃ w, Realizes F o p r g w := by
  classical
  let A := Cap F a b c q
  let B := Cap F a c b (fun i j => ¬q i j)
  have SA := C.sphere S
  have SB := (C.flip S).sphere S
  let w (i : V) := if i ∈ support A then f i else u i
  have old {i : V} (hi : i ∈ support A) : w i = f i := ite_eq_left hi
  have new {i : V} (hi : i ∈ support B) : w i = u i := by
    by_cases k : i ∈ support A
    · exact (old k).trans (e.fixed (C.shared S k hi)).symm
    · exact ite_eq_right k
  refine ⟨w, fun _ h' => (old (SA.active h h')).trans (d.fixed h'), ?_, ?_⟩
  · intro x y xy lt
    by_cases t : q x y
    · have edge := (C.edge S).mpr ⟨xy, .inl t⟩
      rw [old ⟨y, edge⟩, old ⟨x, SA.rev edge⟩]
      exact d.up edge lt
    · have edge := ((C.flip S).edge S).mpr ⟨xy, .inl t⟩
      rw [new ⟨y, edge⟩, new ⟨x, SB.rev edge⟩]
      exact e.up edge lt
  · intro x y z xyz hn
    by_cases t : q x y
    · have face : A x y z := .inl ⟨xyz, t⟩
      rw [old ⟨y, z, face⟩, old ⟨z, x, SA.rot face⟩, old ⟨x, y, SA.rot (SA.rot face)⟩]
      exact d.pos face hn
    · have face : B x y z := .inl ⟨xyz, t⟩
      rw [new ⟨y, z, face⟩, new ⟨z, x, SB.rot face⟩, new ⟨x, y, SB.rot (SB.rot face)⟩]
      exact e.pos face (nonfacial S n xyz)

variable [Finite V]

private theorem separate (H : Ordered F o p r) (B : Frame o p r g) (C : Cut F a b c q)
    (n : ¬ F a b c) (m : ¬ F a c b) (ho : q o p)
    (ih : ∀ G, support G ⊂ support F → ∀ i j k u, Ordered G i j k → Frame i j k u →
      ∃ w, Realizes G i j k u w) : ∃ w, Realizes F o p r g w := by
  have S := H.toSphere
  have A := C.outside H ho
  have I := (C.flip S).inside H (not_not.mpr ho)
  obtain ⟨f, hf⟩ := ih _ (C.smaller S m) _ _ _ _ A B
  have hf' : Frame a b c f := by
    have cap : Cap F a b c q a c b := .inr (.inl ⟨rfl, rfl, rfl⟩)
    have tr : Triangle (Cap F a b c q) a c b :=
      ⟨⟨b, cap⟩, ⟨a, A.rot cap⟩, ⟨c, A.rot (A.rot cap)⟩⟩
    constructor
    · have neq : ¬ Cyc o p r a c b := by
        have := H.outer
        have := S.rot H.outer
        have := S.rot (S.rot H.outer)
        grind only [Cyc]
      have pos := hf.pos cap neq
      rw [turn_rev] at pos
      exact neg_pos.mp pos
    · intro i j hi hj lt
      exact hf.up (tr.edge A.toSphere (by grind only [Corner]) (by grind only [Corner]) lt.ne) lt
  obtain ⟨u, hu⟩ := ih _ ((C.flip S).smaller S n) _ _ _ _ I hf'
  exact join C S n A.outer hf hu

/-- On any finite ordered spherical triangular map with both directions incident at each
interior vertex, any clockwise outer triangle with increasing heights extends to vertex
positions increasing along the oriented edges and giving every other face positive area. -/
theorem Ordered.straighten (H : Ordered F o p r) (B : Frame o p r g) :
    ∃ f, Realizes F o p r g f := by
  induction F using (measure fun G : V → V → V → Prop => (support G).ncard).wf.induction
      generalizing o p r g with
  | h F ih =>
    have go (G : V → V → V → Prop) (h : support G ⊂ support F) (i j k : V) (u : V → ℝ × ℝ)
        (H' : Ordered G i j k) (B' : Frame i j k u) : ∃ w, Realizes G i j k u w :=
      ih G (Set.ncard_lt_ncard h) H' B'
    by_cases base : ∀ x ∈ support F, Corner o p r x
    · exact ⟨g, single H B base⟩
    obtain ⟨i, hi⟩ := not_forall.mp base
    obtain ⟨active, hn⟩ := not_imp.mp hi
    obtain ⟨s, v, T⟩ := H.tip active hn
    by_cases good : ∀ j, Edge F s j → Edge F v j → F s v j ∨ F v s j
    · obtain ⟨a, b, C⟩ := T.collapse H good
      obtain ⟨G, sub⟩ := T.contract H C
      obtain ⟨f, hf⟩ := go _ sub o p r g G B
      exact T.expand H C hf
    obtain ⟨j, bad⟩ := not_forall.mp good
    obtain ⟨sj, bad⟩ := not_imp.mp bad
    obtain ⟨vj, bad⟩ := not_imp.mp bad
    have S := H.toSphere
    obtain ⟨q, C⟩ := S.cut (show Triangle F s v j from ⟨T.edge, vj, S.rev sj⟩)
    have n : ¬ F s v j := fun f => bad (.inl f)
    have m : ¬ F s j v := fun f => bad (.inr (S.rot (S.rot f)))
    by_cases ho : q o p
    · exact separate H B C n m ho go
    · exact separate H B (C.flip S) m n ho go

end SimpleGraph.UpwardFaces
