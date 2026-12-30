/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Equiv
public import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.Topology.Covering.Lemmas

/-!
# Homotopy equivalences lifted to universal covers

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Chapter 0, Exercise 11, p. 19; §1.3, Propositions 1.30, 1.34
  and 1.39, pp. 60, 62 and 71, and Exercise 8, p. 79. Page numbers are printed pages.
-/

public noncomputable section

open Function ContinuousMap
open scoped unitInterval

namespace IsCoveringMap

variable {E X D Y Z : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace D] [TopologicalSpace Y] [TopologicalSpace Z]
  {p : E → X} {q : D → Y}

/-- **Two lifts to a universal cover differ by a unique deck transformation.**
Let $p:E\to X$ be a covering with simply connected, locally path-connected total space.
If two maps from a nonempty connected space to $E$ have the same projection, there is
exactly one deck transformation taking the first lift to the second at every point.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Proposition 1.34, p. 62, for uniqueness of lifts, and
Proposition 1.39, p. 71, for the universal cover's deck action under the hypotheses
there. The comparison for a connected parameter space is derived here. -/
theorem existsUnique_deck_between_lifts [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [ConnectedSpace Z] (hp : IsCoveringMap p) (F G : C(Z, E)) (h : p ∘ F = p ∘ G) :
    ∃! d : deck p, ∀ z, d • F z = G z := by
  let z := Classical.arbitrary Z
  obtain ⟨d, hd⟩ := hp.exists_deck_smul_eq (congrFun h z)
  have eq := hp.eq_of_comp_eq ((d : E ≃ₜ E).continuous.comp F.continuous) G.continuous
    (funext fun t => (deck.proj_smul d (F t)).trans (congrFun h t)) z hd
  exact ⟨d, congrFun eq, fun k hk => hp.deck_eq_of_smul_eq ((hk z).trans hd.symm)⟩

/-- **Lifting a homotopy to the identity ends at a deck transformation.**
Let $p:E\to X$ be a covering with simply connected, locally path-connected total space.
Given a homotopy from $u:X\to X$ to the identity and a lift $U:E\to E$ of $u\circ p$,
the homotopy pulled back along $p$ lifts from $U$ to a deck transformation. The lifted
tracks project to the prescribed tracks at every time, not only at the endpoints.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Proposition 1.30, p. 60, for homotopy lifting, and
Proposition 1.39, p. 71, for deck transformations of the universal cover. The stated
endpoint correction for a lifted self-map is derived here. -/
theorem exists_deck_homotopy [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {u : C(X, X)} (H : u.Homotopy (.id X))
    (U : C(E, E)) (hU : ∀ z, p (U z) = u (p z)) :
    ∃ d : deck p, ∃ K : U.Homotopy (ContinuousMap.ofClass (d : E ≃ₜ E)),
      ∀ t z, p (K (t, z)) = H (t, p z) := by
  let A := (H.compContinuousMap ⟨p, hp.continuous⟩).toContinuousMap
  have h₀ (z : E) : A (0, z) = p (U z) := (H.apply_zero (p z)).trans (hU z).symm
  let L := hp.liftHomotopy A U h₀
  have proj (t : I) (z : E) : p (L (t, z)) = H (t, p z) :=
    congrFun (hp.liftHomotopy_lifts A U h₀) (t, z)
  obtain ⟨d, hd, _⟩ := hp.existsUnique_deck_between_lifts (.id E) (L.curry 1)
    (funext fun z => ((proj 1 z).trans (H.apply_one (p z))).symm)
  exact ⟨d, ⟨L, hp.liftHomotopy_zero A U h₀, fun z => (hd z).symm⟩, proj⟩

-- Independent left and right homotopy inverses agree up to homotopy, as in Chapter 0,
-- Exercise 11. Keep the left one so that its projection is the specified inverse map.
private lemma useLeftInverse {F : C(E, D)} {L R : C(D, E)} (hl : (L.comp F).Homotopic (.id E))
    (hr : (F.comp R).Homotopic (.id D)) : (F.comp L).Homotopic (.id D) := by
  have h : L.Homotopic R := (Homotopic.comp (Homotopic.refl L) hr.symm).trans
    (Homotopic.comp hl (Homotopic.refl R))
  exact (Homotopic.comp (Homotopic.refl F) h).trans hr

private abbrev deckMap (d : deck p) : C(E, E) := .ofClass (d : E ≃ₜ E)

-- First correct arbitrary supplied lifts of the two inverse maps.
private theorem homotopyEquiv_of_lifts [SimplyConnectedSpace E] [SimplyConnectedSpace D]
    [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace D]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : X ≃ₕ Y) (F : C(E, D)) (G : C(D, E))
    (hF : ∀ a, q (F a) = e (p a)) (hG : ∀ b, p (G b) = e.symm (q b)) :
    ∃ T : E ≃ₕ D, T.toFun = F ∧ ∀ b, p (T.symm b) = e.symm (q b) := by
  obtain ⟨d, K, _⟩ := hp.exists_deck_homotopy e.left_inv.some (G.comp F)
    (fun z => (hG _).trans (congrArg e.symm (hF z)))
  obtain ⟨c, M, _⟩ := hq.exists_deck_homotopy e.right_inv.some (F.comp G)
    (fun z => (hF _).trans (congrArg e (hG z)))
  let L := (deckMap d⁻¹).comp G
  let R := G.comp (deckMap c⁻¹)
  have hl : (L.comp F).Homotopic (.id E) := by
    have h : ((deckMap d⁻¹).comp (deckMap d)) = .id E := by
      ext z; exact inv_smul_smul d z
    exact h ▸ Homotopic.comp (Homotopic.refl (deckMap d⁻¹)) ⟨K⟩
  have hr : (F.comp R).Homotopic (.id D) := by
    have h : ((deckMap c).comp (deckMap c⁻¹)) = .id D := by
      ext z; exact smul_inv_smul c z
    exact h ▸ Homotopic.comp (show (F.comp G).Homotopic (deckMap c) from ⟨M⟩)
      (Homotopic.refl (deckMap c⁻¹))
  exact ⟨⟨F, L, hl, useLeftInverse hl hr⟩, rfl, fun b => (deck.proj_smul d⁻¹ (G b)).trans (hG b)⟩

/-- **A prescribed lift of a base homotopy equivalence is a homotopy equivalence.**
Let $p:E\to X$ and $q:D\to Y$ be coverings with simply connected, locally path-connected
total spaces. If $F:E\to D$ lifts $f\circ p$ for a homotopy equivalence $f:X\to Y$, then
$F$ is the forward map of a homotopy equivalence. Its inverse can be taken to project to
the specified homotopy inverse of $f$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 8, p. 79, poses the homotopy equivalence of the
total spaces; Chapter 0, Exercise 11, p. 19, poses the two-sided inverse criterion. The
specified forward lift and inverse projection are derived here. -/
theorem homotopyEquiv_of_lift [SimplyConnectedSpace E] [SimplyConnectedSpace D]
    [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace D]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : X ≃ₕ Y) (F : C(E, D))
    (hF : ∀ a, q (F a) = e (p a)) :
    ∃ T : E ≃ₕ D, T.toFun = F ∧ ∀ b, p (T.symm b) = e.symm (q b) := by
  let a := Classical.arbitrary E
  have ha : e.symm (e (p a)) ∈ Set.range p := hp.isClopen_range.connectedComponent_subset
    (Set.mem_range_self a) (pathComponent_subset_component _ ⟨(e.left_inv.some.evalAt (p a)).symm⟩)
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨G, ⟨_, hG⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    (e.invFun.comp ⟨q, hq.continuous⟩) (F a) a' (ha'.trans (congrArg e.symm (hF a)).symm)
  exact hp.homotopyEquiv_of_lifts hq e F G hF (congrFun hG)

/-- **Lifting a homotopy equivalence with a prescribed value over the basepoint.**
Let two coverings have locally path-connected bases and simply connected total spaces.
Given a base homotopy equivalence and a pair of points over corresponding base values,
there is a homotopy equivalence upstairs sending the first point to the second. Its two
maps project to the given forward and inverse maps. No basepoint condition is imposed
on the inverse or the inverse homotopies.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 8, p. 79, poses equivalence of the universal
covers; Propositions 1.33–1.34, pp. 61–62, give based lifting and uniqueness. The
prescribed normalization and commuting squares are derived here. -/
theorem exists_based_lift_homotopyEquiv [SimplyConnectedSpace E] [SimplyConnectedSpace D]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : X ≃ₕ Y) (a : E) (b : D)
    (hb : q b = e (p a)) : ∃ T : E ≃ₕ D, T a = b ∧ (∀ z, q (T z) = e (p z)) ∧
      ∀ z, p (T.symm z) = e.symm (q z) := by
  have := hp.locallyPathConnectedSpace
  have := hq.locallyPathConnectedSpace
  obtain ⟨F, ⟨ha, hF⟩, _⟩ := hq.existsUnique_continuousMap_lifts
    (e.toFun.comp ⟨p, hp.continuous⟩) a b hb
  obtain ⟨T, hT, h⟩ := hp.homotopyEquiv_of_lift hq e F (congrFun hF)
  exact ⟨T, (DFunLike.congr_fun hT a).trans ha,
    fun z => (congrArg q (DFunLike.congr_fun hT z)).trans (congrFun hF z), h⟩

/-- **Universal covers of homotopy equivalent spaces are homotopy equivalent.**
For two homotopy equivalent locally path-connected spaces, with the target preconnected,
the total spaces of any simply connected coverings are homotopy equivalent.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 8, p. 79, for path-connected locally path-connected bases. In the
formulation above both bases are still path-connected; this is not an extension to
disconnected bases. -/
theorem nonempty_homotopyEquiv_of_simplyConnected_covers [SimplyConnectedSpace E]
    [SimplyConnectedSpace D] [PreconnectedSpace Y]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : X ≃ₕ Y) : Nonempty (E ≃ₕ D) := by
  let a := Classical.arbitrary E
  obtain ⟨b, hb⟩ := hq.surjective (e (p a))
  obtain ⟨T, _⟩ := hp.exists_based_lift_homotopyEquiv hq e a b hb
  exact ⟨T⟩

end IsCoveringMap
