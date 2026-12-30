/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.GenericDrawing
public import MathlibExt.GraphTheory.PlanarQueueNumber.Straddle

/-! # Uniqueness of an empty triangular face on one side of an edge -/

namespace PlanarQueueNumber.Geometry

open SimpleGraph

/-- **Left-face candidate.** An empty triangular face candidate on the left of the directed base
$ab$. All three sides are edges and no placed vertex is strictly to the left of all three cyclic
sides. -/
@[expose] public def LeftCandidate {V : Type*} (G : SimpleGraph V) (f : V → ℝ × ℝ)
    (a b c : V) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ 0 < orient (f a) (f b) (f c) ∧
    ∀ z, ¬ (0 < orient (f a) (f b) (f z) ∧ 0 < orient (f b) (f c) (f z) ∧
      0 < orient (f c) (f a) (f z))

private theorem cross_forbidden {V : Type*} {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hs : Separated G f) {a b c d : V} (hac : G.Adj a c) (hbd : G.Adj b d)
    (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d)
    (hc : 0 < orient (f a) (f b) (f c)) (hd : 0 < orient (f a) (f b) (f d))
    (hx : 0 < orient (f a) (f c) (f d)) (hy : 0 < orient (f b) (f c) (f d)) : False := by
  apply hs _ _ _ _ hac hbd hab had hcb hcd
  apply intersect_of_straddle
  · rw [orient_swap (f a) (f b) (f c)]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hx
  · rw [orient_cyclic (f a) (f b) (f d), orient_swap (f b) (f c) (f d)]
    exact mul_neg_of_pos_of_neg hd (neg_neg_of_pos hy)

/-- **Uniqueness on the left.** In a crossing-free general-position placement, a directed edge has
at most one empty triangular face candidate to its left. -/
public theorem leftCandidate_unique {V : Type*} {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hs : Separated G f) (hgp : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → orient (f u) (f v) (f w) ≠ 0)
    {a b c d : V} (h₁ : LeftCandidate G f a b c) (h₂ : LeftCandidate G f a b d) : c = d := by
  obtain ⟨hab, hbc, hca, hc, ec⟩ := h₁
  obtain ⟨_, hbd, hda, hd, ed⟩ := h₂
  by_contra hcd
  have hx := hgp a c d hca.ne.symm hda.ne.symm hcd
  have hy := hgp b c d hbc.ne hbd.ne hcd
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · apply cross_forbidden hs hda.symm hbc hab.ne hca.ne.symm hbd.ne.symm (Ne.symm hcd) hd hc
    · rwa [orient_swap (f a) (f c) (f d), neg_pos]
    · rwa [orient_swap (f b) (f c) (f d), neg_pos]
  · apply ec d ⟨hd, hy, ?_⟩
    rwa [orient_cyclic (f d) (f c) (f a), orient_cyclic (f a) (f d) (f c),
      orient_swap (f a) (f c) (f d), neg_pos]
  · apply ed c ⟨hc, ?_, ?_⟩
    · rwa [orient_swap (f b) (f c) (f d), neg_pos]
    · rwa [orient_cyclic (f c) (f d) (f a), orient_cyclic (f a) (f c) (f d)]
  · exact cross_forbidden hs hca.symm hbd hab.ne hda.ne.symm hbc.ne.symm hcd hc hd hx hy

end PlanarQueueNumber.Geometry
