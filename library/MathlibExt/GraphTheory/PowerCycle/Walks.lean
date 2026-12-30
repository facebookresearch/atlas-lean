/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PowerCycle.Signatures
public import MathlibExt.Combinatorics.SimpleGraph.Circumference
import Mathlib.Data.Nat.Find
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Restricted walks and pieces of circuits

`Reach` bounds the cost of getting from one vertex to another, permitting repetitions.
`Piece` records an exact positive length with a set reserved for its distinct interior
vertices. Its endpoints need not be in that set. Two pieces can be joined at a fresh
vertex, including when the resulting piece closes a circuit.
-/

@[expose] public section

open SimpleGraph Finset

namespace MathlibExt.GraphTheory.PowerCycle

variable {V : Type*} {G : SimpleGraph V} {A B X Y Z : Finset V} {x y z : V} {n m : ℕ}

/-- A walk of at most `n` steps staying in `X`, including its two endpoints. -/
def Reach (G : SimpleGraph V) (X : Finset V) (x y : V) (n : ℕ) : Prop :=
  ∃ w : G.Walk x y, w.length ≤ n ∧ ∀ u ∈ w.support, u ∈ X

/-- An `n`-edge route whose interior vertices are distinct and all belong to `X`.
No condition is imposed here on whether the endpoints belong to `X`. -/
def Piece (G : SimpleGraph V) (X : Finset V) (x y : V) (n : ℕ) : Prop :=
  ∃ l, Route G x l y ∧ l.length + 1 = n ∧ l.Nodup ∧ ∀ u ∈ l, u ∈ X

/-- Any route gives a walk with the indicated support and edge count, by
`SimpleGraph.Walk.ofSupport`, `support_ofSupport` and `length_ofSupport`. -/
theorem Route.walk {l : List V} (h : Route G x l y) :
    ∃ w : G.Walk x y, w.support = x :: (l ++ [y]) ∧ w.length = l.length + 1 := by
  let p := Walk.ofSupport (x :: (l ++ [y])) (List.cons_ne_nil _ _) h
  have e : (x :: (l ++ [y])).getLast (List.cons_ne_nil _ _) = y := by simp
  exact ⟨p.copy rfl e, (Walk.support_copy p rfl e).trans (Walk.support_ofSupport _ h),
    (Walk.length_copy p rfl e).trans ((Walk.length_ofSupport _ h).trans (by simp))⟩

/-- The support of a nonempty walk splits into its two endpoints and an interior. -/
theorem interior (w : G.Walk x y) (h : ¬w.Nil) :
    ∃ l, w.support = x :: (l ++ [y]) ∧ Route G x l y ∧ w.length = l.length + 1 := by
  cases w with
  | nil => exact (h .nil).elim
  | cons e w =>
    have he : (Walk.cons e w).support = x :: (w.support.dropLast ++ [y]) := by
      rw [w.dropLast_support_concat, Walk.support_cons]
    refine ⟨_, he, ?_, by simp⟩
    unfold Route
    rw [← he]
    exact (Walk.cons e w).isChain_adj_support

/-- A circuit of at least three steps gives a cycle in the walk sense, by
`SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length`. -/
theorem Circuit.mem (h : Circuit G n) (hn : 3 ≤ n) : n ∈ G.cycleLengths := by
  obtain ⟨a, l, hc, hd, hl⟩ := h
  obtain ⟨w, hw, he⟩ := hc.walk
  have hne : ¬w.Nil := fun h => by have := h.length_eq_zero; omega
  refine mem_cycleLengths.mpr ⟨a, w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨?_, by omega⟩, he.trans hl⟩
  rw [Walk.isPath_def, w.support_tail_of_not_nil hne, hw, List.tail_cons]
  exact (List.nodup_append_comm (l₁ := [a]) (l₂ := l)).mp hd

/-- Every circuit is even under a proper Boolean coloring, by
`SimpleGraph.Coloring.even_length_iff_congr` on its closed walk. -/
theorem Circuit.even (h : Circuit G n) (d : V → Bool)
    (hd : ∀ u v, G.Adj u v → d u ≠ d v) : Even n := by
  obtain ⟨a, l, hc, -, hl⟩ := h
  obtain ⟨w, -, he⟩ := hc.walk
  let c : G.Coloring Bool := Coloring.mk d (fun {u v} g => hd u v g)
  rw [← hl, ← he]
  exact (c.even_length_iff_congr w).mpr Iff.rfl

/-- Reversing an exact piece preserves the reserved set. -/
theorem Piece.symm (h : Piece G X x y n) : Piece G X y x n := by
  obtain ⟨l, hc, hl, hd, hs⟩ := h
  refine ⟨l.reverse, ?_, by simpa using hl, List.nodup_reverse.mpr hd, by simpa using hs⟩
  have hr := (List.isChain_reverse (R := G.Adj) (l := x :: (l ++ [y]))).mpr
    (List.IsChain.imp (R := G.Adj) (fun _ _ e => e.symm) hc)
  simpa [Route] using hr

/-- A larger reservation still contains the interior of a piece. -/
theorem Piece.mono (h : Piece G X x y n) (hs : X ⊆ Y) : Piece G Y x y n := by
  obtain ⟨l, hc, hl, hd, ht⟩ := h
  exact ⟨l, hc, hl, hd, fun u hu => hs (ht u hu)⟩

/-- Join pieces with disjoint reservations at a vertex outside both. The new
reservation must include the old reservations and the joining vertex. -/
theorem Piece.join (p : Piece G X x y n) (q : Piece G Y y z m) (hd : Disjoint X Y)
    (hx : y ∉ X) (hy : y ∉ Y) (hX : X ⊆ Z) (hY : Y ⊆ Z) (hz : y ∈ Z) :
    Piece G Z x z (n + m) := by
  obtain ⟨l, hl, el, dl, sl⟩ := p
  obtain ⟨r, hr, er, dr, sr⟩ := q
  refine ⟨l ++ y :: r, route_split.mpr ⟨hl, hr⟩, by simp; omega,
    List.nodup_append.mpr ⟨dl, List.nodup_cons.mpr ⟨fun h => hy (sr _ h), dr⟩, ?_⟩, ?_⟩
  · rintro u hu v hv rfl
    rcases List.mem_cons.mp hv with rfl | h
    · exact hx (sl _ hu)
    exact Finset.disjoint_left.mp hd (sl _ hu) (sr _ h)
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact hX (sl _ h)
    rcases List.mem_cons.mp h with rfl | h
    · exact hz
    exact hY (sr _ h)

/-- A piece returning to its start with the start outside the reservation is a circuit. -/
theorem Piece.close (p : Piece G X x x n) (hx : x ∉ X) : Circuit G n := by
  obtain ⟨l, hc, hl, hd, hs⟩ := p
  exact ⟨x, l, hc, List.nodup_cons.mpr ⟨fun g => hx (hs _ g), hd⟩, hl⟩

/-- A walk of length at most `n` starting in `X` may stay at its start. -/
theorem Reach.refl (hx : x ∈ X) : Reach G X x x n := by
  exact ⟨.nil, Nat.zero_le _, by simpa using hx⟩

/-- A restricted walk stays valid when the allowed set and the budget grow. -/
theorem Reach.mono (p : Reach G X x y n) (h : X ⊆ Y) (b : n ≤ m) : Reach G Y x y m := by
  obtain ⟨w, hw, hs⟩ := p
  exact ⟨w, hw.trans b, fun u hu => h (hs _ hu)⟩

/-- Reverse a restricted walk at the same cost. -/
theorem Reach.symm (p : Reach G X x y n) : Reach G X y x n := by
  obtain ⟨w, hw, hs⟩ := p
  exact ⟨w.reverse, by simpa, by simpa using hs⟩

/-- Compose two restricted walks, adding the budgets. -/
theorem Reach.trans (p : Reach G X x y n) (q : Reach G X y z m) : Reach G X x z (n + m) := by
  obtain ⟨w, hw, hs⟩ := p
  obtain ⟨v, hv, ht⟩ := q
  refine ⟨w.append v, by rw [Walk.length_append]; omega, fun u hu => ?_⟩
  exact ((Walk.mem_support_append_iff _ _).mp hu).elim (hs u) (ht u)

/-- One further edge costs one step if its endpoint lies in the allowed set. -/
theorem Reach.step (p : Reach G X x y n) (e : G.Adj y z) (hz : z ∈ X) : Reach G X x z (n + 1) := by
  obtain ⟨w, hw, hs⟩ := p.symm
  apply Reach.symm
  refine ⟨Walk.cons e.symm w, by simp [hw], ?_⟩
  simpa [hz] using hs

/-- A zero budget forces the two endpoints to coincide. -/
theorem Reach.zero (p : Reach G X x y 0) : x = y := by
  obtain ⟨w, hw, -⟩ := p
  exact (Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)).eq

/-- If the endpoints differ, the last edge can be removed from a restricted walk. -/
theorem Reach.prev (p : Reach G X x y (n + 1)) (ne : x ≠ y) :
    ∃ z ∈ X, Reach G X x z n ∧ G.Adj z y := by
  obtain ⟨w, hw, hs⟩ := p.symm
  cases w with
  | nil => exact (ne rfl).elim
  | @cons _ v _ e w =>
    have ht (u) (hu : u ∈ w.support) := hs u (by simp [hu])
    exact ⟨v, ht _ w.start_mem_support, Reach.symm ⟨w, by simpa using hw, ht⟩, e.symm⟩

/-- Extract a piece from any nontrivial simple walk. The reservation need only include
the vertices other than the endpoints. -/
theorem piece_of_path (p : G.Walk x y) (hp : p.IsPath) (hne : ¬p.Nil)
    (hs : ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ X) : Piece G X x y p.length := by
  obtain ⟨l, e, hc, hl⟩ := interior p hne
  have h := hp.support_nodup
  rw [e, List.nodup_cons, List.nodup_append] at h
  refine ⟨l, hc, hl.symm, h.2.1, fun u hu => hs u (by simp [e, hu]) ?_ ?_⟩
  · exact fun eq => h.1 (List.mem_append_left _ (eq ▸ hu))
  · exact h.2.2.2 u hu y (by simp)

/-- If disjoint sets can be joined within the budget inside `X`, there is such a
piece whose interior avoids both sets, by minimizing the length. -/
theorem trim [DecidableEq V] (hd : Disjoint A B) (h : ∃ x ∈ A, ∃ y ∈ B, Reach G X x y n) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ k ≤ n, Piece G (X \ (A ∪ B)) x y k := by
  classical
  let P (k : ℕ) := ∃ x ∈ A, ∃ y ∈ B, Reach G X x y k
  have ex : ∃ k, P k := ⟨n, h⟩
  obtain ⟨x, hx, y, hy, w, hw, hs⟩ := Nat.find_spec ex
  have ne : x ≠ y := fun e => Finset.disjoint_left.mp hd hx (e ▸ hy)
  obtain ⟨l, hc, hl, dl, sl⟩ := piece_of_path w.bypass w.bypass_isPath
    (Walk.not_nil_of_ne ne) (X := X) (fun _ h _ _ => hs _ (w.support_bypass_subset_support h))
  have b := w.length_bypass_le_length.trans hw
  refine ⟨x, hx, y, hy, _, b.trans (Nat.find_min' ex h), l, hc, hl, dl, ?_⟩
  intro u hu
  refine mem_sdiff.mpr ⟨sl _ hu, ?_⟩
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hu
  obtain ⟨hp, hq⟩ := route_split.mp hc
  have hX := hs x w.start_mem_support
  have hY := hs y w.end_mem_support
  have hU := sl _ hu
  simp only [List.length_append, List.length_cons] at hl
  intro hmem
  rcases mem_union.mp hmem with hA | hB
  · obtain ⟨p, ep, lp⟩ := hq.walk
    apply Nat.find_min ex (show p.length < Nat.find ex by omega)
    refine ⟨u, hA, y, hy, p, le_rfl, ?_⟩
    have tt : ∀ z ∈ t, z ∈ X := fun z hz => sl z (by simp [hz])
    intro a ha
    rw [ep, List.mem_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | h' | rfl
    · exact hU
    · exact tt _ h'
    exact hY
  · obtain ⟨p, ep, lp⟩ := hp.walk
    apply Nat.find_min ex (show p.length < Nat.find ex by omega)
    refine ⟨x, hx, u, hB, p, le_rfl, ?_⟩
    have tt : ∀ z ∈ s, z ∈ X := fun z hz => sl z (by simp [hz])
    intro a ha
    rw [ep, List.mem_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | h' | rfl
    · exact hX
    · exact tt _ h'
    exact hU

/-- Any restricted walk between distinct vertices yields a piece of no greater length
whose interior avoids both endpoints. -/
theorem Reach.piece [DecidableEq V] (p : Reach G X x y n) (h : x ≠ y) :
    ∃ k ≤ n, Piece G (X \ {x, y}) x y k := by
  obtain ⟨u, hu, v, hv, k, hk, hp⟩ := trim (A := {x}) (B := {y}) (by simp [h])
    (show ∃ u ∈ ({x} : Finset V), ∃ v ∈ ({y} : Finset V), Reach G X u v n from
      ⟨x, by simp, y, by simp, p⟩)
  simp only [mem_singleton] at hu hv
  subst u v
  exact ⟨k, hk, by simpa using hp⟩

end MathlibExt.GraphTheory.PowerCycle
