/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Covering.Deck
import MathlibExt.Topology.Covering.DeckTransformations

/-!
# Deck transformations of an orbit projection

A group acting by homeomorphisms defines deck transformations of its orbit projection.
If each point has an open neighbourhood whose translates by distinct elements are disjoint,
the projection is a covering and its deck transformations act transitively on each fibre.
For a nonempty path-connected total space, translation identifies the acting group with the
whole deck group. The multiplication on deck transformations is composition, not its opposite.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  condition (∗) and Proposition 1.40(a)–(b), p. 72. Page numbers here are those of that edition.
-/

public section

open Topology Set

namespace MulAction

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E]

private def actDeck : G →* deck (Quotient.mk (orbitRel G E)) where
  toFun g := ⟨Homeomorph.smul g, funext fun _ ↦ orbitRel.Quotient.quotient_smul_eq⟩
  map_one' := Subtype.ext (Homeomorph.ext (one_smul G))
  map_mul' g h := Subtype.ext (Homeomorph.ext (mul_smul g h))

variable (hU : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
  Pairwise (fun g h : G ↦ Disjoint ((g • ·) '' U) ((h • ·) '' U)))

include hU in
private lemma isQuotientCoveringMap_orbit :
    IsQuotientCoveringMap (Quotient.mk (orbitRel G E)) G where
  __ := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint x := by
    obtain ⟨U, ho, hx, hd⟩ := hU x
    refine ⟨U, ho.mem_nhds hx, fun g hi ↦ ?_⟩
    by_contra hg
    obtain ⟨y, hy, hy'⟩ := hi
    exact Set.disjoint_left.mp (hd hg) hy ⟨y, hy', one_smul G y⟩

include hU in
/-- **Normality of the orbit covering.** Let a group $G$ act by homeomorphisms on a space $E$.
Suppose each point has an open neighbourhood $U$ for which $gU$ and $hU$ are disjoint whenever
$g\ne h$. Give $E/G$ the quotient topology. Then the orbit projection $p:E\to E/G$ is a covering
map, and whenever $p(x)=p(y)$ there is a deck transformation of $p$ that sends $x$ to $y$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=81),
online edition, §1.3, Proposition 1.40(a), p. 72. -/
theorem orbitProjection_normal :
    let p := Quotient.mk (orbitRel G E)
    IsCoveringMap p ∧ ∀ x y : E, p x = p y → ∃ d : deck p, d • x = y := by
  refine ⟨(isQuotientCoveringMap_orbit hU).isCoveringMap, fun x y h ↦ ?_⟩
  obtain ⟨g, hg⟩ := (isQuotientCoveringMap_orbit hU).apply_eq_iff_mem_orbit.mp h.symm
  exact ⟨actDeck g, hg⟩

variable [PathConnectedSpace E]

/-- **Deck group of the orbit projection.** Let a group $G$ act by homeomorphisms on a nonempty
path-connected space $E$. Suppose each point has an open neighbourhood whose translates by
distinct group elements are disjoint. For the orbit projection $p:E\to E/G$ to the quotient
space, translation gives a group isomorphism $G\cong\operatorname{Deck}(p)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=81),
online edition, §1.3, Proposition 1.40(b), p. 72. -/
noncomputable def orbitProjectionDeckEquiv (hU : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
    Pairwise (fun g h : G ↦ Disjoint ((g • ·) '' U) ((h • ·) '' U))) :
    G ≃* deck (Quotient.mk (orbitRel G E)) := by
  let h := isQuotientCoveringMap_orbit hU
  let x : E := Classical.arbitrary E
  apply MulEquiv.ofBijective actDeck
  constructor
  · intro g g' he
    have := h.isCancelSMul
    exact IsCancelSMul.right_cancel g g' x (congrArg (fun d : deck _ ↦ d • x) he)
  · intro d
    obtain ⟨g, hg⟩ := h.apply_eq_iff_mem_orbit.mp (deck.proj_smul d x)
    exact ⟨g, h.isCoveringMap.deck_eq_of_smul_eq (e := x) hg⟩

/-- **Translation formula for the orbit deck isomorphism.** Let $G$ act by homeomorphisms on a
nonempty path-connected space $E$ so that each point has an open neighbourhood with pairwise
disjoint translates. Under the isomorphism from $G$ to the deck group of $E\to E/G$, the image
of $g$ sends each $x\in E$ to $g\cdot x$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=81),
online edition, §1.3, proof of Proposition 1.40(b), p. 72. -/
theorem orbitProjectionDeckEquiv_smul (g : G) (x : E) :
    orbitProjectionDeckEquiv hU g • x = g • x := by
  change g • x = g • x
  exact Eq.refl _

end MulAction
