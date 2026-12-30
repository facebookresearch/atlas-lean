/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HexagonFreeCount.Hexagon
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Middle edges of three-edge paths

In a hexagon-free graph two paths with the same endpoints have intersecting middle edges.
Keeping the middle vertices ordered handles the possibility that two paths traverse the same
middle edge in opposite directions.
-/

@[expose] public section

open Finset SimpleGraph
namespace MathlibExt.GraphTheory.HexagonFreeCount

variable {V : Type*} {G : SimpleGraph V}

/-- **Middle vertices of a three-edge path.** In a simple graph, $a,b$ are the ordered middle
vertices of a path from $u$ to $v$ if all four vertices are distinct and the consecutive pairs
are adjacent. -/
def PathMid (G : SimpleGraph V) (u v a b : V) : Prop :=
  [u,a,b,v].Nodup ∧ G.Adj u a ∧ G.Adj a b ∧ G.Adj b v

private theorem mid_intersects (free : (cycleGraph 6).Free G) {u v a b c d : V}
    (h₁ : PathMid G u v a b) (h₂ : PathMid G u v c d) : a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra! h
  obtain ⟨hd₁, hua, hab, hbv⟩ := h₁
  obtain ⟨hd₂, huc, hcd, hdv⟩ := h₂
  apply free (hexagon (a := u) (b := a) (c := b) (d := v) (e := d) (f := c) ?_
    hua hab hbv hdv.symm hcd.symm huc.symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at hd₁ hd₂ ⊢
  grind

/-- **A path in a closed neighborhood.** All four specified vertices lie in the closed
neighborhood of a single vertex of the graph. -/
def Central (G : SimpleGraph V) (u v a b : V) : Prop :=
  ∃ w, (w = u ∨ G.Adj w u) ∧ (w = v ∨ G.Adj w v) ∧ (w = a ∨ G.Adj w a) ∧ (w = b ∨ G.Adj w b)

private theorem central_or_uniform (free : (cycleGraph 6).Free G) {u v a b : V}
    (path : PathMid G u v a b) : Central G u v a b ∨
    ((¬G.Adj a v) ∧ (∀ c d, PathMid G u v c d → c = a)) ∨
    ((¬G.Adj b u) ∧ (∀ c d, PathMid G u v c d → d = b)) := by
  classical
  by_cases hav : G.Adj a v
  · exact Or.inl ⟨a, Or.inr path.2.1.symm, Or.inr hav, Or.inl rfl, Or.inr path.2.2.1⟩
  by_cases hbu : G.Adj b u
  · exact Or.inl ⟨b, Or.inr hbu, Or.inr path.2.2.2, Or.inr path.2.2.1.symm, Or.inl rfl⟩
  have shape {c d} (h : PathMid G u v c d) : c = a ∨ d = b := by
    rcases mid_intersects free path h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hav h.2.2.2).elim
    · exact (hbu h.2.1.symm).elim
    · exact Or.inr rfl
  by_cases left : ∀ c d, PathMid G u v c d → c = a
  · exact Or.inr (Or.inl ⟨hav, left⟩)
  by_cases right : ∀ c d, PathMid G u v c d → d = b
  · exact Or.inr (Or.inr ⟨hbu, right⟩)
  push Not at left right
  obtain ⟨c, d, hcb, hca⟩ := left
  obtain ⟨e, f, haf, hfb⟩ := right
  obtain rfl := (shape hcb).resolve_left hca
  obtain rfl := (shape haf).resolve_right hfb
  rcases mid_intersects free hcb haf with he | he | he | he
  · exact (hca he).elim
  · subst f
    exact Or.inl ⟨c, Or.inr hcb.2.1.symm, Or.inr haf.2.2.2,
      Or.inr haf.2.2.1.symm, Or.inr hcb.2.2.1⟩
  · exact (path.2.2.1.ne he.symm).elim
  · exact (hfb he.symm).elim

open Classical in
/-- **Middle pairs for two endpoints.** In a finite simple graph this finset consists of the
ordered middle pairs of simple three-edge paths from the first endpoint to the second. -/
noncomputable def middles [Fintype V] (G : SimpleGraph V) (u v : V) : Finset (V × V) :=
  univ.filter fun p => PathMid G u v p.1 p.2

open Classical in
/-- **Nonadjacent pair with large codegree.** Two vertices of a finite graph are distinct, are
not adjacent, and have at least three common neighbors. -/
def Rich [Fintype V] (G : SimpleGraph V) (w u : V) : Prop :=
  w ≠ u ∧ ¬G.Adj w u ∧ 3 ≤ (G.neighborFinset w ∩ G.neighborFinset u).card

open Classical in
/-- **Classification at high multiplicity.** In a finite hexagon-free graph suppose there are at
least three simple three-edge paths from $u$ to $v$. For each such path $(u,a,b,v)$, either the
whole path lies in a single closed neighborhood, or one of the pairs $(a,v),(b,u)$ consists of
distinct nonadjacent vertices with at least three common neighbors. -/
theorem central_or_rich [Fintype V] (free : (cycleGraph 6).Free G) {u v a b : V}
    (many : 3 ≤ (middles G u v).card) (p : PathMid G u v a b) :
    Central G u v a b ∨ Rich G a v ∨ Rich G b u := by
  classical
  have mid {z : V × V} (hz : z ∈ middles G u v) : PathMid G u v z.1 z.2 := (mem_filter.mp hz).2
  have nd := p.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at nd
  rcases central_or_uniform free p with hc | ⟨hna, ha⟩ | ⟨hnb, hb⟩
  · exact Or.inl hc
  · refine Or.inr (Or.inl ⟨by grind, hna, many.trans ?_⟩)
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      have h := mid hz
      have hz' := ha _ _ h
      change z.2 ∈ G.neighborFinset a ∩ G.neighborFinset v
      simp only [mem_inter, mem_neighborFinset]
      rw [← hz']
      exact ⟨h.2.2.1, h.2.2.2.symm⟩
    · intro z hz z' hz' hh
      exact Prod.ext ((ha _ _ (mid hz)).trans (ha _ _ (mid hz')).symm) hh
  · refine Or.inr (Or.inr ⟨by grind, hnb, many.trans ?_⟩)
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      have h := mid hz
      have hz' := hb _ _ h
      change z.1 ∈ G.neighborFinset b ∩ G.neighborFinset u
      simp only [mem_inter, mem_neighborFinset]
      rw [← hz']
      exact ⟨h.2.2.1.symm, h.2.1⟩
    · intro z hz z' hz' hh
      exact Prod.ext hh ((hb _ _ (mid hz)).trans (hb _ _ (mid hz')).symm)

end MathlibExt.GraphTheory.HexagonFreeCount
