/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.BallRecentering

/-! # Rooted ball isomorphisms respecting marks on ordered pairs -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

variable {V W U A : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
variable {m : V → V → A} {s : W → W → A} {t : U → U → A} {u : V} {v : W} {w : U} {r : ℕ}

/-- **Marked ball agreement.** Two rooted graphs with marks on ordered vertex pairs agree to
radius $r$ if their induced radius-$r$ balls have a root-preserving isomorphism preserving
the marks of all pairs in the ball. The balls use natural graph distance.

Source: Local definition for local limits with modular edge labels; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def MarkedBallMatch (G : SimpleGraph V) (H : SimpleGraph W) (m : V → V → A) (s : W → W → A)
    (u : V) (v : W) (r : ℕ) : Prop :=
  ∃ e : ball G u r ≃g ball H v r, (e ⟨u, by simp⟩ : W) = v ∧
    ∀ x y, m x.val y.val = s (e x) (e y)

/-- **Symmetry of marked ball agreement.** A rooted mark-preserving ball isomorphism has a rooted
mark-preserving inverse $f^{-1}$.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem MarkedBallMatch.symm (h : MarkedBallMatch G H m s u v r) :
    MarkedBallMatch H G s m v u r := by
  obtain ⟨e, he, hmark⟩ := h
  have hv : e ⟨u, by simp⟩ = ⟨v, by simp⟩ := Subtype.ext he
  refine ⟨e.symm, by simp [← hv], fun x y => ?_⟩
  simpa using (hmark (e.symm x) (e.symm y)).symm

/-- **Transitivity of marked ball agreement.** Mark-preserving rooted isomorphisms of balls of a
common radius $r$ compose.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem MarkedBallMatch.trans (h : MarkedBallMatch G H m s u v r)
    (h' : MarkedBallMatch H K s t v w r) :
    MarkedBallMatch G K m t u w r := by
  obtain ⟨a, ha, ham⟩ := h
  obtain ⟨b, hb, hbm⟩ := h'
  have hv : a ⟨u, by simp⟩ = ⟨v, by simp⟩ := Subtype.ext ha
  exact ⟨a.trans b, (congrArg (fun z => (b z).val) hv).trans hb,
    fun x y => (ham x y).trans (hbm (a x) (a y))⟩

/-- **A marked isomorphism matches all balls.** A graph isomorphism preserving ordered-pair marks
identifies marked balls of every radius $r$ about corresponding vertices.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem markedBallMatch_of_iso (e : G ≃g H) (he : e u = v) (hm : ∀ x y, m x y = s (e x) (e y))
    (r : ℕ) : MarkedBallMatch G H m s u v r := by
  subst v
  let b : ball G u r ≃g ball H (e u) r := {
    toFun := fun x => ⟨e x, (e.dist_eq u x).trans_le x.property⟩
    invFun := fun y => ⟨e.symm y, by
      simpa only [RelIso.apply_symm_apply] using (e.dist_eq u (e.symm y)).symm.trans_le
        (show H.dist (e u) (e (e.symm y)) ≤ r by simpa using y.property)⟩
    left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (e.apply_symm_apply _)
    map_rel_iff' := e.map_rel_iff }
  exact ⟨b, rfl, fun x y => hm x y⟩

/-- **Interior marked balls agree.** Within two marked balls matched by a rooted isomorphism,
a vertex with a radius-$r$ buffer and its image have matching marked radius-$r$ balls.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem recentered_match {R : ℕ} (hc : G.Connected) (hd : H.Connected)
    (e : ball G u R ≃g ball H v R) (he : (e ⟨u, by simp⟩ : W) = v)
    (hm : ∀ x y, m x.val y.val = s (e x) (e y)) (x : {z // G.dist u z ≤ R})
    (hbuf : G.dist u x + r ≤ R) : MarkedBallMatch G H m s x.val (e x).val r := by
  have hbuf' : H.dist v (e x) + r ≤ R := by rwa [image_dist hc hd e he x]
  exact ⟨recenterBallIso hc hd e x hbuf hbuf', rfl,
    fun a b => hm (enlargeAt hc x hbuf a) (enlargeAt hc x hbuf b)⟩

end MathlibExt.Probability.PercolationLocality
