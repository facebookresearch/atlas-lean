/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.PinnedTypes
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Transport of incoming and outgoing finite marked edge-type counts -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped ENNReal

variable {V W U A : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {v : W} {R : ℕ}

/-- **Embedding a neighbour in the root ball.** At radius at least $1$ each neighbour of the
centre defines a vertex in its closed ball.

Source: Local definition for local limits with modular edge labels; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def neighborInBall (hR : 1 ≤ R) (x : G.neighborSet u) : {z // G.dist u z ≤ R} :=
  ⟨x.val, (G.dist_le x.property.toWalk).trans hR⟩

/-- **A neighbour maps to a neighbour.** A root-preserving isomorphism of radius at least $1$
sends the lift of any neighbour of the first root to a neighbour of the second.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem image_neighbor (hR : 1 ≤ R) (e : ball G u R ≃g ball H v R)
    (he : (e ⟨u, by simp⟩ : W) = v) (x : G.neighborSet u) :
    (e (neighborInBall hR x)).val ∈ H.neighborSet v := by
  have h : H.Adj (e ⟨u, by simp⟩).val (e (neighborInBall hR x)).val := e.map_rel_iff.mpr x.property
  rwa [he] at h

/-- **Neighbour bijection of a rooted ball match.** A centre-preserving graph isomorphism of
balls of radius at least $1$ restricts to a bijection of the two neighbour sets.

Source: Local definition for local limits with modular edge labels; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def neighborBallEquiv (hR : 1 ≤ R) (e : ball G u R ≃g ball H v R)
    (he : (e ⟨u, by simp⟩ : W) = v) : G.neighborSet u ≃ H.neighborSet v := by
  have hs : (e.symm ⟨v, by simp⟩ : V) = u := by
    have hv : e ⟨u, by simp⟩ = ⟨v, by simp⟩ := Subtype.ext he
    simp [← hv]
  exact {
    toFun := fun x => ⟨_, image_neighbor hR e he x⟩
    invFun := fun y => ⟨_, image_neighbor hR e.symm hs y⟩
    left_inv := fun x => Subtype.ext (congrArg (fun a : {z // G.dist u z ≤ R} => a.val)
      (e.symm_apply_apply (neighborInBall hR x)))
    right_inv := fun y => Subtype.ext (congrArg (fun a : {z // H.dist v z ≤ R} => a.val)
      (e.apply_symm_apply (neighborInBall hR y))) }

/-- **Indicator of a directed marked type.** For reference centre $a$, pin $b$, and radius $r$,
this indicator is one on an ordered pair $(x,y)$ when the marked ball centred at $y$ with
pin $x$ agrees with the reference ball; otherwise it is zero.

Source: Local definition for local limits with modular edge labels; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def typeIndicator (K : SimpleGraph U) (t : U → U → A) (a b : U) (r : ℕ)
    (G : SimpleGraph V) (m : V → V → A) (x y : V) : ℝ≥0∞ := by
  classical
  exact if MarkedBallMatch K G (pinMark t b) (pinMark m x) a y r then 1 else 0

/-- **Transport of a type indicator.** A pinned rooted match from one observed ball to another
preserves the value of the $0$–$1$ indicator for any reference type.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem typeIndicator_eq {m : V → V → A} {s : W → W → A} {r : ℕ} {x y : V} {x' y' : W}
    (h : MarkedBallMatch G H (pinMark m x) (pinMark s x') y y' r)
    (K : SimpleGraph U) (t : U → U → A) (a b : U) :
    typeIndicator K t a b r G m x y = typeIndicator K t a b r H s x' y' := by
  classical
  have hiff : MarkedBallMatch K G (pinMark t b) (pinMark m x) a y r ↔
      MarkedBallMatch K H (pinMark t b) (pinMark s x') a y' r :=
    ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
  simp only [typeIndicator, hiff]

attribute [inherit_doc typeIndicator] typeIndicator.eq_1

end MathlibExt.Probability.PercolationLocality
