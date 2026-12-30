/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PolygonalDrawing
public import MathlibExt.GraphTheory.HexagonFreeCount.BlockMatching
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Graphs assembled from partial matchings

Orient each base edge by a linear order and assign it a partial matching. The resulting graph
determines every assigned matching.
-/

@[expose] public section
open SimpleGraph

namespace MathlibExt.GraphTheory.HexagonFreeCount.BlockMatching

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) {k : ℕ}

/-- **Increasingly oriented edge.** In a simple graph on linearly ordered vertices, this is an
adjacent ordered pair with first vertex strictly smaller than the second. -/
abbrev OrEdge := SimpleGraph.PolygonalDrawing.OrderedEdge G

/-- **Orientation by the vertex order.** Forgetting the orientation is a bijection from the
increasingly oriented edges of a linearly ordered simple graph to its edges. -/
noncomputable def orientEquiv : OrEdge G ≃ G.edgeSet :=
  Equiv.ofBijective (fun d => (⟨s(d.val.1,d.val.2), d.property.2⟩ : G.edgeSet)) (by
    constructor
    · rintro ⟨⟨a,b⟩,hab,hGab⟩ ⟨⟨c,d⟩,hcd,hGcd⟩ h
      have hs := Sym2.eq_iff.mp (congrArg Subtype.val h)
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (lt_asymm hab hcd)
    · rintro ⟨e, he⟩
      induction e with | _ a b =>
        change G.Adj a b at he
        rcases lt_or_gt_of_ne he.ne with h | h
        · exact ⟨⟨(a,b),h,he⟩, rfl⟩
        · exact ⟨⟨(b,a),h,he.symm⟩, Subtype.ext Sym2.eq_swap⟩)

/-- **Forward matched pair.** An ordered pair of labelled vertices is matched forward when its
base vertices form an increasingly oriented edge and the matching on that edge pairs its labels. -/
def Forward (D : OrEdge G → Code k) (x y : V × Fin k) : Prop :=
  ∃ h : x.1 < y.1 ∧ G.Adj x.1 y.1, Rel (D ⟨(x.1,y.1), h⟩) x.2 y.2

/-- **Partial-matching blowup.** Replace each vertex of a linearly ordered graph by a block of
size $k$; two new vertices are adjacent exactly when their labels are matched on their
increasingly oriented base edge. -/
def liftGraph (D : OrEdge G → Code k) : SimpleGraph (V × Fin k) where
  Adj x y := Forward G D x y ∨ Forward G D y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun ⟨h,_⟩ => lt_irrefl _ h.1) (fun ⟨h,_⟩ => lt_irrefl _ h.1)⟩

/-- **Projection of a partial-matching blowup.** Sending each labelled vertex to its base vertex
is a homomorphism from the blowup to the base graph. -/
def projection (D : OrEdge G → Code k) : liftGraph G D →g G where
  toFun := Prod.fst
  map_rel' := fun h => h.elim (fun ⟨h,_⟩ => h.2) (fun ⟨h,_⟩ => h.2.symm)

/-- **Local injectivity of the projection.** Neighbors of the same vertex of a partial-matching
blowup with the same base vertex coincide. -/
theorem locally_injective (D : OrEdge G → Code k) {w x y : V × Fin k}
    (hx : (liftGraph G D).Adj w x) (hy : (liftGraph G D).Adj w y)
    (he : (projection G D) x = (projection G D) y) : x = y := by
  obtain ⟨w,i⟩ := w
  obtain ⟨x,j⟩ := x
  obtain ⟨y,l⟩ := y
  change x = y at he
  subst y
  refine congrArg (fun z : Fin k => (x, z)) ?_
  rcases hx with ⟨hw, h⟩ | ⟨hw, h⟩ <;> rcases hy with ⟨hw', h'⟩ | ⟨hw', h'⟩
  · exact right_unique h h'
  · exact False.elim (lt_asymm hw.1 hw'.1)
  · exact False.elim (lt_asymm hw.1 hw'.1)
  · exact left_unique h h'

private theorem oriented_adj {D : OrEdge G → Code k} {e : OrEdge G} {i j : Fin k} :
    (liftGraph G D).Adj (e.val.1,i) (e.val.2,j) ↔ Rel (D e) i j := by
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · exact False.elim (lt_asymm e.property.1 h.1)
  · intro h
    exact Or.inl ⟨e.property, h⟩

/-- **Distinct assignments give distinct blowups.** The graph on the labelled blocks determines
the partial matching on each oriented base edge. -/
theorem injective_lift : Function.Injective (liftGraph G (k := k)) := by
  intro D E h
  funext e
  apply rel_ext
  intro i j
  rw [← oriented_adj G (D := D), ← oriented_adj G (D := E), h]

end MathlibExt.GraphTheory.HexagonFreeCount.BlockMatching
