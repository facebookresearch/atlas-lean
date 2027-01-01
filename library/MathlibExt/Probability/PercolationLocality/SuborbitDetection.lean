/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.MarkedGluing

/-! # Detecting marked stabilizer orbits on a finite set by a ball of finite radius -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

variable {V A : Type*} {G : SimpleGraph V} {m : V → V → A} {o v w : V}

/-- **Marked rooted suborbit.** The suborbit through $v$ at a root $o$ consists of the images
of $v$ under all graph automorphisms fixing $o$ and preserving the ordered-pair marks.

Source: Local definition for local limits with modular edge labels; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def markedSuborbit (G : SimpleGraph V) (m : V → V → A) (o v : V) : Set V :=
  {w | ∃ e : G ≃g G, e o = o ∧ e v = w ∧ ∀ x y, m x y = m (e x) (e y)}

/-- **A marked suborbit test at finite radius.** There must be a marked automorphism of the
closed radius-$r$ ball at $o$ fixing its centre and sending $v$ to $w$ if $v$ is in the ball.
When $v$ is outside the ball the last condition imposes no restriction.

Source: Local definition for local limits with modular edge labels; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def matchesAtRadius (G : SimpleGraph V) (m : V → V → A) (o v w : V) (r : ℕ) : Prop :=
  ∃ e : ball G o r ≃g ball G o r, (e ⟨o, by simp⟩ : V) = o ∧
    (∀ x, x.val = v → (e x : V) = w) ∧ ∀ x y, m x.val y.val = m (e x) (e y)

private theorem matches_of_suborbit (hw : w ∈ markedSuborbit G m o v) (r : ℕ) :
    matchesAtRadius G m o v w r := by
  obtain ⟨a, ha, hav, ham⟩ := hw
  have hr (x : V) : G.dist o (a x) = G.dist o x := by simpa only [ha] using a.dist_eq o x
  let b : ball G o r ≃g ball G o r := {
    toFun := fun x => ⟨a x, (hr x).trans_le x.property⟩
    invFun := fun y => ⟨a.symm y, (hr _).symm.trans_le (by simpa using y.property)⟩
    left_inv := fun _ => Subtype.ext (a.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (a.apply_symm_apply _)
    map_rel_iff' := a.map_rel_iff }
  exact ⟨b, ha, fun x hx => (congrArg a hx).trans hav, fun x y => ham x y⟩

private theorem matches_antitone (hc : G.Connected) : Antitone (matchesAtRadius G m o v w) := by
  intro i j hij h
  obtain ⟨e, he, hv, hm⟩ := h
  exact ⟨restrictBallIso hc hc hij e he, he, fun x hx => hv ⟨x.val, x.property.trans hij⟩ hx,
    fun x y => hm ⟨x.val, x.property.trans hij⟩ ⟨y.val, y.property.trans hij⟩⟩

private theorem suborbit_of_matches [G.LocallyFinite] (hc : G.Connected)
    (h : ∀ r, matchesAtRadius G m o v w r) : w ∈ markedSuborbit G m o v := by
  obtain ⟨a, hao, hav, ham⟩ := marked_iso_of_all_balls hc hc m m
    (fun x y => x = v → y = w) h
  exact ⟨a, hao, hav v rfl, ham⟩

/-- **Finite-radius determination of a marked suborbit.** In a connected locally finite graph,
for any finite set of candidate images of $v$, all sufficiently large rooted balls distinguish
exactly those candidates that are images under global mark-preserving automorphisms fixing
the root. This applies in particular to all neighbours of the root at once.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exists_radius_detecting_suborbit [G.LocallyFinite] (hc : G.Connected)
    (m : V → V → A) (o v : V) (F : Finset V) :
    ∃ R, ∀ r ≥ R, ∀ w ∈ F, matchesAtRadius G m o v w r ↔ w ∈ markedSuborbit G m o v := by
  classical
  have witness (w : V) : ∃ r, matchesAtRadius G m o v w r → w ∈ markedSuborbit G m o v := by
    by_contra! h
    exact (h 0).2 (suborbit_of_matches hc (fun r => (h r).1))
  choose k hk using witness
  refine ⟨F.sup k, fun r hr w hw => ⟨fun hm => hk w ?_, fun h => matches_of_suborbit h r⟩⟩
  exact matches_antitone hc ((Finset.le_sup hw).trans hr) hm

end MathlibExt.Probability.PercolationLocality
