/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.BallRestriction
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # Recentring an isomorphism on a ball with room around the new centre -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {v : W} {r R : ℕ}

/-- **A smaller ball stays inside a larger ball.** In a connected graph the radius-$r$ ball
around $x$ lies in the radius-$R$ ball about $u$ if $d(u,x)+r\le R$.

Source: Local definition for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def enlargeAt (hc : G.Connected) (x : {z // G.dist u z ≤ R}) (h : G.dist u x + r ≤ R)
    (y : {z // G.dist x.val z ≤ r}) : {z // G.dist u z ≤ R} :=
  ⟨y.val, hc.dist_triangle.trans ((Nat.add_le_add_left y.property _).trans h)⟩

/-- **Short paths transfer at an interior centre.** If the radius-$r$ neighbourhood of $x$
has room inside an isomorphism of radius-$R$ balls, the image of a vertex within distance
$r$ of $x$ lies within distance $r$ of the image of $x$.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem image_dist_le_at (hc : G.Connected) (e : ball G u R ≃g ball H v R)
    (x y : {z // G.dist u z ≤ R}) (hx : G.dist u x + r ≤ R) (hy : G.dist x.val y.val ≤ r) :
    H.dist (e x).val (e y).val ≤ r := by
  classical
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x.val y.val
  let S := {z | G.dist u z ≤ R}
  have hs (z : V) (hz : z ∈ w.support) : z ∈ S := by
    have hshort := (G.dist_le (w.takeUntil z hz)).trans (w.length_takeUntil_le_length hz)
    exact hc.dist_triangle.trans ((Nat.add_le_add_left (hshort.trans (hw.trans_le hy)) _).trans hx)
  let inc := (SimpleGraph.Embedding.induce (G := H) {z | H.dist v z ≤ R}).toHom
  let p := ((w.induce S hs).map e.toHom).map inc
  apply (H.dist_le p).trans
  change (((w.induce S hs).map e.toHom).map inc).length ≤ r
  rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_induce]
  exact hw.trans_le hy

/-- **Recentring a ball isomorphism.** In connected graphs, an isomorphism on two radius-$R$
balls restricts to the radius-$r$ balls about $x$ and its image when both centres lie at
most $R-r$ from their respective roots and $r\le R$.

Source: Local definition for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def recenterBallIso (hc : G.Connected) (hd : H.Connected) (e : ball G u R ≃g ball H v R)
    (x : {z // G.dist u z ≤ R}) (hx : G.dist u x + r ≤ R) (hx' : H.dist v (e x) + r ≤ R) :
    ball G x.val r ≃g ball H (e x).val r where
  toFun z := ⟨(e (enlargeAt hc x hx z)).val, image_dist_le_at hc e x _ hx z.property⟩
  invFun z := ⟨(e.symm (enlargeAt hd (e x) hx' z)).val, by
    simpa only [RelIso.symm_apply_apply] using
      image_dist_le_at hd e.symm (e x) (enlargeAt hd (e x) hx' z) hx' z.property⟩
  left_inv z := Subtype.ext (congrArg (fun a : {w // G.dist u w ≤ R} => a.val)
    (e.symm_apply_apply (enlargeAt hc x hx z)))
  right_inv z := Subtype.ext (congrArg (fun a : {w // H.dist v w ≤ R} => a.val)
    (e.apply_symm_apply (enlargeAt hd (e x) hx' z)))
  map_rel_iff' := fun {z w} => e.map_rel_iff (a := enlargeAt hc x hx z) (b := enlargeAt hc x hx w)

end MathlibExt.Probability.PercolationLocality
