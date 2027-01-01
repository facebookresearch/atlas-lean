/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.MarkedBallMatch
public import MathlibExt.Probability.PercolationLocality.SuborbitDetection

/-! # Marked ball types with a distinguished second vertex -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

variable {V W A : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m : V → V → A} {s : W → W → A} {u : V} {v : W} {R r : ℕ}

/-- **Mark with a distinguished vertex.** Adjoin to each ordered-pair mark the proposition that
its first coordinate equals the distinguished vertex $v$.

Source: Local definition for local limits with modular edge labels; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def pinMark (m : V → V → A) (a x y : V) : A × Prop := (m x y, x = a)

/-- **Agreement with a distinguished vertex.** A mark-preserving global isomorphism yields
agreement at every radius $r$ after distinguishing corresponding second vertices.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem pinMatch_of_iso (e : G ≃g H) (hm : ∀ a b, m a b = s (e a) (e b)) (a b : V) (r : ℕ) :
    MarkedBallMatch G H (pinMark m b) (pinMark s (e b)) a (e a) r := by
  apply markedBallMatch_of_iso e rfl
  intro x y
  exact Prod.ext (hm x y) (propext e.injective.eq_iff.symm)

/-- **Interior agreement with a pin.** In a marked ball isomorphism, distinguishing a vertex $v$
and its image $f(v)$ preserves agreement of all smaller marked balls whose radius fits about
their new centre in the original ball.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem recentered_pinMatch (hc : G.Connected) (hd : H.Connected)
    (e : ball G u R ≃g ball H v R) (he : (e ⟨u, by simp⟩ : W) = v)
    (hm : ∀ x y, m x.val y.val = s (e x) (e y)) (x y : {z // G.dist u z ≤ R})
    (hbuf : G.dist u x + r ≤ R) :
    MarkedBallMatch G H (pinMark m y.val) (pinMark s (e y).val) x.val (e x).val r := by
  apply recentered_match hc hd e he _ x hbuf
  intro a b
  refine Prod.ext (hm a b) (propext ⟨fun h => ?_, fun h => ?_⟩)
  · exact congrArg (fun z => (e z).val) (Subtype.ext h : a = y)
  · exact congrArg Subtype.val (e.injective (Subtype.ext h))

/-- **A successful pin test maps the pin.** When a pinned vertex $v$ is in a rooted ball, any
matching marked ball of the same graph about the same root carries it to the new pin.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem matchesAtRadius_of_pinMatch {x y : V}
    (h : MarkedBallMatch G G (pinMark m x) (pinMark m y) u u r) :
    matchesAtRadius G m u x y r := by
  obtain ⟨e, he, hm⟩ := h
  refine ⟨e, he, fun a ha => ?_, fun a b => congrArg Prod.fst (hm a b)⟩
  exact (iff_of_eq (congrArg Prod.snd (hm a a))).mp ha

/-- **Reflexivity of marked agreement.** Every rooted marked ball $B(o,r)$ agrees with itself.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem markedBallMatch_refl (G : SimpleGraph V) (m : V → V → A) (u : V) (r : ℕ) :
    MarkedBallMatch G G m m u u r := ⟨SimpleGraph.Iso.refl, rfl, fun _ _ => rfl⟩

end MathlibExt.Probability.PercolationLocality
