/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.LocalBalls
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # Restricting rooted isomorphisms to smaller balls -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {o : V} {p : W} {R r : ℕ}

/-- **Distances from the centre of a ball.** In a connected graph, the distance from the centre
to any vertex of an induced closed ball agrees with their distance in the ambient graph $G$.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem ball_dist_from_root (hc : G.Connected) (x : {z // G.dist o z ≤ R}) :
    (ball G o R).dist ⟨o, by simp⟩ x = G.dist o x := by
  classical
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist o x.val
  let S := {z | G.dist o z ≤ R}
  have hs : ∀ z ∈ w.support, z ∈ S := fun z hz =>
    ((G.dist_le (w.takeUntil z hz)).trans (w.length_takeUntil_le_length hz)).trans (hw ▸ x.property)
  let walk := w.induce S hs
  apply le_antisymm
  · exact ((ball G o R).dist_le walk).trans ((SimpleGraph.Walk.length_induce hs).trans_le hw.le)
  · exact (SimpleGraph.Embedding.induce S (G := G)).toHom.dist_le ⟨walk⟩

/-- **Radial distance under a rooted isomorphism.** In connected graphs a centre-preserving
isomorphism between closed balls preserves ambient distance from the centre $o$.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem image_dist (hc : G.Connected) (hd : H.Connected) (e : ball G o R ≃g ball H p R)
    (he : (e ⟨o, by simp⟩ : W) = p) (x : {z // G.dist o z ≤ R}) :
    H.dist p (e x) = G.dist o x := by
  have hroot : e ⟨o, by simp⟩ = ⟨p, by simp⟩ := Subtype.ext he
  rw [← ball_dist_from_root hd (e x), ← hroot, e.dist_eq, ball_dist_from_root hc x]

/-- **Restriction of a rooted ball isomorphism.** An isomorphism between closed balls of
radius $R$ in connected graphs that sends centre to centre restricts to an isomorphism
between the concentric balls of every radius $r\le R$.

Source: Local definition for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def restrictBallIso (hc : G.Connected) (hd : H.Connected) (hr : r ≤ R)
    (e : ball G o R ≃g ball H p R) (he : (e ⟨o, by simp⟩ : W) = p) : ball G o r ≃g ball H p r := by
  have he' : (e.symm ⟨p, by simp⟩ : V) = o := by
    have hroot : e ⟨o, by simp⟩ = ⟨p, by simp⟩ := Subtype.ext he
    simp [← hroot]
  exact {
    toFun := fun x => ⟨(e ⟨x.val, x.property.trans hr⟩).val,
      (image_dist hc hd e he ⟨x.val, x.property.trans hr⟩).trans_le x.property⟩
    invFun := fun y => ⟨(e.symm ⟨y.val, y.property.trans hr⟩).val,
      (image_dist hd hc e.symm he' ⟨y.val, y.property.trans hr⟩).trans_le y.property⟩
    left_inv := fun x => Subtype.ext (congrArg (fun z : {a // G.dist o a ≤ R} => z.val)
      (e.symm_apply_apply ⟨x.val, x.property.trans hr⟩))
    right_inv := fun y => Subtype.ext (congrArg (fun z : {a // H.dist p a ≤ R} => z.val)
      (e.apply_symm_apply ⟨y.val, y.property.trans hr⟩))
    map_rel_iff' := fun {x y} => e.map_rel_iff (a := ⟨x.val, x.property.trans hr⟩)
      (b := ⟨y.val, y.property.trans hr⟩) }

end MathlibExt.Probability.PercolationLocality
