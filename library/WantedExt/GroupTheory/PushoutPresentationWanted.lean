/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Presentation of the pushout of two group homomorphisms

The group with one generator per element of each factor, multiplication relations within each
factor and amalgamation relations over the common source, is a pushout of the two homomorphisms;
every other pushout in the same universe is isomorphic to it by a unique isomorphism respecting
both factor maps.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

namespace MathlibExt.GroupTheory.PushoutPresentationWanted

universe uA uG1 uG2

def pushoutPresentationRels {A : Type uA} {G1 : Type uG1} {G2 : Type uG2}
    [Group A] [Group G1] [Group G2]
    (α1 : A →* G1) (α2 : A →* G2) : Set (FreeGroup (G1 ⊕ G2)) :=
  { w |
    (∃ g h : G1, w = FreeGroup.of (Sum.inl g) * FreeGroup.of (Sum.inl h) *
      (FreeGroup.of (Sum.inl (g * h)))⁻¹) ∨
    (∃ g h : G2, w = FreeGroup.of (Sum.inr g) * FreeGroup.of (Sum.inr h) *
      (FreeGroup.of (Sum.inr (g * h)))⁻¹) ∨
    (∃ a : A, w = FreeGroup.of (Sum.inl (α1 a)) *
      (FreeGroup.of (Sum.inr (α2 a)))⁻¹) }

/-- **Presentation of the pushout of two group homomorphisms.** Let `α1 : A →* G1` and
`α2 : A →* G2` be group homomorphisms, and let `P` be the group presented with one generator
`x_{i,g}` for each `g ∈ Gᵢ` (`i = 1, 2`, the two families kept disjoint) and relations
`x_{i,g} x_{i,h} = x_{i,gh}` for `g, h ∈ Gᵢ` and `x_{1,α1 a} = x_{2,α2 a}` for `a ∈ A`. Then `P`,
with the homomorphisms `g ↦ x_{i,g}` from the two factors, is a pushout of `α1` and `α2`: the
factor maps agree on `A`, and every pair of homomorphisms out of `G1` and `G2` that agree on `A`
extends to `P` by a unique homomorphism. Moreover, every other pushout of `α1` and `α2` in
`Type (max uG1 uG2)` (tested against groups in that same universe, see below) is isomorphic to
`P` by a unique isomorphism respecting both factor maps.

Universes: with `A : Type uA`, `G1 : Type uG1` and `G2 : Type uG2`, the presented group `P`
lives in `Type (max uG1 uG2)`; `P`'s own universal property is universe-polymorphic in the test
group `K`, while the uniqueness clause quantifies over pushouts `Q` in `Type (max uG1 uG2)`
tested against groups `K` in that same universe (pushouts in `Grp.{max uG1 uG2}`).

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg, version of July 29, 2022,
§1.3.2, Definition 1.3.6 and Theorem 1.3.9 with its construction, pp. 33–35,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem_wanted pushoutPresentation {A : Type uA} {G1 : Type uG1} {G2 : Type uG2}
    [Group A] [Group G1] [Group G2]
    (α1 : A →* G1) (α2 : A →* G2) :
    ∃ (i1 : G1 →* PresentedGroup (pushoutPresentationRels α1 α2))
      (i2 : G2 →* PresentedGroup (pushoutPresentationRels α1 α2)),
      (∀ g, i1 g = PresentedGroup.of (Sum.inl g)) ∧
      (∀ g, i2 g = PresentedGroup.of (Sum.inr g)) ∧
      i1.comp α1 = i2.comp α2 ∧
      (∀ (K : Type*) [Group K] (f1 : G1 →* K) (f2 : G2 →* K),
        f1.comp α1 = f2.comp α2 →
        ∃! u : PresentedGroup (pushoutPresentationRels α1 α2) →* K,
          u.comp i1 = f1 ∧ u.comp i2 = f2) ∧
      (∀ (Q : Type (max uG1 uG2)) [Group Q] (j1 : G1 →* Q) (j2 : G2 →* Q),
        j1.comp α1 = j2.comp α2 →
        (∀ (K : Type (max uG1 uG2)) [Group K] (f1 : G1 →* K) (f2 : G2 →* K),
          f1.comp α1 = f2.comp α2 →
          ∃! u : Q →* K, u.comp j1 = f1 ∧ u.comp j2 = f2) →
        ∃! e : PresentedGroup (pushoutPresentationRels α1 α2) ≃* Q,
          (e : PresentedGroup (pushoutPresentationRels α1 α2) →* Q).comp i1 = j1 ∧
          (e : PresentedGroup (pushoutPresentationRels α1 α2) →* Q).comp i2 = j2)

end MathlibExt.GroupTheory.PushoutPresentationWanted
