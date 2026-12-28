/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.BagQueueLift

/-!
# The queue-number bound in terms of treewidth

## References

* [V. Wiechert, *On the Queue-Number of Graphs with Bounded Tree-Width*
  (§3)][wiechert2017queuenumber].
-/

namespace PlanarQueueNumber

open SimpleGraph

universe u

private theorem no_edge_of_zero {V : Type*} {G : SimpleGraph V} (E : BoundedElimination G 0)
    {x y : V} (hadj : G.Adj x y) : False := by
  classical
  have noLater {a b : V} (h : G.Adj a b) (hlt : E.rank a < E.rank b) : False := by
    have bound := E.bound a {b} (by intro z hz; obtain rfl := Finset.mem_singleton.mp hz; exact ⟨h,
      hlt⟩)
    simp at bound
  rcases lt_or_gt_of_ne (E.injective.ne hadj.ne) with h | h
  · exact noLater hadj h
  · exact noLater hadj.symm h

/-- **Strict queues from an elimination order.** A finite graph with a perfect elimination ranking
of width $k$ admits a strict queue layout with $2^k-1$ colors. The conclusion includes distinct
colors for a common right endpoint. -/
public theorem strictQueues_of_elimination (k : ℕ) : ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
    BoundedElimination G k → Nonempty (StrictQueues G (2^k-1)) := by
  classical
  induction k with
  | zero =>
    intro V inst G E
    exact ⟨⟨E.rank,(fun _ _ => 0),E.injective,(fun h => (no_edge_of_zero E h).elim),
      (fun h => (no_edge_of_zero E h).elim),(fun h => (no_edge_of_zero E h).elim)⟩⟩
  | succ k ih =>
    intro V inst G E
    let finiteV : Fintype V := Fintype.ofFinite V
    let Q := BagQueues.ofLayouts (fun b : V => (ih (E.inBag b)).some)
    have recurrence : 2*(2^k-1)+1 = 2^(k+1)-1 := by
      rw [pow_succ]; have pos : 0 < (2:ℕ)^k := pow_pos (by decide) _; omega
    rw [← recurrence]
    exact ⟨queuesOfAnchors Q (E.anchors Q)⟩

/-- **Restriction of a layout.** Restricting a strict queue layout to a subgraph on the same
vertex set preserves its order, colors, and right-endpoint condition. -/
public def StrictQueues.restrict {V : Type*} {G H : SimpleGraph V} {k : ℕ} (Q : StrictQueues H k)
    (sub : G ≤ H) : StrictQueues G k :=
  ⟨Q.pos,Q.col,Q.inj,(fun h => Q.bound (sub h)),(fun h h' => Q.nest (sub h) (sub h')),
    (fun h h' => Q.right (sub h) (sub h'))⟩

/-- **Strict queues for bounded treewidth.** A finite graph of treewidth at most $k$ admits a
layout with at most $2^k-1$ queues in which distinct edges ending at the same right endpoint
receive distinct colors. At treewidth eight this gives $255$ queues.

Source: [V. Wiechert, *On the Queue-Number of Graphs with Bounded Tree-Width*
(§3, reduction to $k$-trees and Theorems 6–7)][wiechert2017queuenumber]. -/
public theorem strictQueues_of_treewidth {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasTreewidthAtMost k) : Nonempty (StrictQueues G (2^k-1)) := by
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨_,hle,⟨E⟩⟩ := bounded_elimination_completion h
  obtain ⟨Q⟩ := strictQueues_of_elimination k E
  exact ⟨Q.restrict hle⟩

-- Evaluate an ordered-endpoint color on an unordered pair by taking the earlier vertex first.
public def sortPair {V : Type*} (o : V → ℕ) (ho : Function.Injective o) (f : V → V → ℕ) :
    Sym2 V → ℕ :=
  Sym2.lift ⟨fun a b => if o a ≤ o b then f a b else f b a, by
    intro a b
    rcases lt_trichotomy (o a) (o b) with h | h | h
    · simp [h.le, h.not_ge]
    · cases ho h
      rfl
    · simp [h.le, h.not_ge]⟩

-- On endpoints already in order the lift recovers the original color.
public theorem sortPair_of_le {V : Type*} {o : V → ℕ} (ho : Function.Injective o)
    (f : V → V → ℕ) {a b : V} (hab : o a ≤ o b) : sortPair o ho f s(a, b) = f a b := by
  simp [sortPair, hab]

/-- **Colors on unordered edges.** A strict queue layout gives colors on the graph's unordered
edge subtype. The same map separates both strictly nested edges and distinct edges at a common
right endpoint. -/
public theorem StrictQueues.edge_assignment {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (Q : StrictQueues G k) :
    ∃ q : G.edgeSet → Fin k,
    (∀ a b c d (hu : G.Adj a d) (hv : G.Adj b c), Q.pos a < Q.pos b → Q.pos b < Q.pos c →
      Q.pos c < Q.pos d →
      q ⟨s(a,d), G.mem_edgeSet.mpr hu⟩ ≠ q ⟨s(b,c), G.mem_edgeSet.mpr hv⟩) ∧
    (∀ a b d (hu : G.Adj a d) (hv : G.Adj b d), Q.pos a < Q.pos b → Q.pos b < Q.pos d →
      q ⟨s(a,d), G.mem_edgeSet.mpr hu⟩ ≠ q ⟨s(b,d), G.mem_edgeSet.mpr hv⟩) := by
  let color := sortPair Q.pos Q.inj Q.col
  have color_of_lt {u v : V} (h : Q.pos u < Q.pos v) : color s(u,v) = Q.col u v :=
    sortPair_of_le Q.inj Q.col h.le
  have bounded (e : Sym2 V) (he : e ∈ G.edgeSet) : color e < k := by
    induction e using Sym2.ind with
    | _ a b =>
      have h := G.mem_edgeSet.mp he
      rcases lt_or_gt_of_ne (Q.inj.ne h.ne) with hh | hh
      · rw [color_of_lt hh]; exact Q.bound h hh
      · rw [Sym2.eq_swap,color_of_lt hh]; exact Q.bound h.symm hh
  refine ⟨fun e => ⟨color e.val,bounded _ e.property⟩,?_,?_⟩
  · intro a b c d ha hb h₁ h₂ h₃ he
    have eq : color s(a,d) = color s(b,c) := congrArg Fin.val he
    rw [color_of_lt (h₁.trans (h₂.trans h₃)),color_of_lt h₂] at eq
    exact Q.nest ha hb h₁ h₂ h₃ eq
  · intro a b d ha hb h₁ h₂ he
    have eq : color s(a,d) = color s(b,d) := congrArg Fin.val he
    rw [color_of_lt (h₁.trans h₂),color_of_lt h₂] at eq
    exact Q.right ha hb h₁ h₂ eq

end PlanarQueueNumber
