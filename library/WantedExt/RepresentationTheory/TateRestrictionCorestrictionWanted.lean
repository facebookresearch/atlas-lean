/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.RepresentationTheory.TateShapiro

/-!
# Restriction and corestriction on Tate cohomology

This target uses the Shapiro isomorphism to compare cohomology across a subgroup inclusion.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.RepresentationTheory.TateRestrictionCorestrictionWanted

open CategoryTheory

open Classical in
/-- **Restriction and corestriction on Tate cohomology.** For a commutative ring `k`, a finite
group `G` and a subgroup `H`, in every integer degree there are `k`-linear maps, natural in
the `G`-representation `A`, between its Tate cohomology and that of `Rep.res H.subtype A`.
Restriction is induced by the unit of `Rep.resCoindAdjunction`, followed by Shapiro;
corestriction is inverse Shapiro followed by the map induced by the counit of
`Rep.coindResAdjunction`. The natural transformations take values in `ModuleCat k`, so their
components are `k`-linear. The existential `hsh` asserts the prerequisite's statement and
selects its compatible Shapiro family; the prerequisite is not assumed as a hypothesis.

Source: [J. S. Milne, *Class Field Theory*, version 4.03 (2020)
(Ch. II, §3, p. 79; Examples 1.27(b) and 1.29, pp. 69–70)][milne2020classfield]
(not read; unverified). -/
public theorem_wanted restriction_corestriction (k G : Type u) [CommRing k] [Group G]
    [Fintype G] (H : Subgroup G) :
    ∃ hsh : type_of% (TateShapiroWanted.shapiro k G H),
      ∃ res : ∀ n : ℤ, tateCohomologyFunctor (R := k) (G := G) n ⟶
          Rep.resFunctor.{u} H.subtype ⋙ tateCohomologyFunctor (R := k) (G := H) n,
        ∃ cor : ∀ n : ℤ,
            Rep.resFunctor.{u} H.subtype ⋙ tateCohomologyFunctor (R := k) (G := H) n ⟶
              tateCohomologyFunctor (R := k) (G := G) n,
          ∀ (n : ℤ) (A : Rep.{u} k G),
            (res n).app A =
                (tateCohomologyFunctor (R := k) (G := G) n).map
                    ((Rep.resCoindAdjunction k H.subtype).unit.app A) ≫
                  ((hsh.choose n).app (Rep.res H.subtype A)).hom ∧
              (cor n).app A =
                ((hsh.choose n).app (Rep.res H.subtype A)).inv ≫
                  (tateCohomologyFunctor (R := k) (G := G) n).map
                    ((Rep.coindResAdjunction k H).counit.app A)

open Classical in
/-- **Corestriction after restriction on Tate cohomology.** For a commutative ring `k`, a finite
group `G` and a subgroup `H`, take restriction and corestriction in every integer degree `n` as in
`restriction_corestriction`: restriction is the map induced by the unit of
`Rep.resCoindAdjunction` followed by Shapiro, and corestriction is inverse Shapiro followed by the
map induced by the counit of `Rep.coindResAdjunction`. Then, for every `G`-representation `A`:

* corestriction after restriction is multiplication by the index `(G : H)` on the Tate cohomology
  of `A` in degree `n`;
* if every element of the Tate cohomology of `Rep.res H.subtype A` in degree `n` is zero, then
  `(G : H)` kills every element of the Tate cohomology of `A` in degree `n`;
* the order of `G` kills every element of the Tate cohomology of `A` in every degree.

As in `restriction_corestriction`, the existential `hsh` asserts the statement of
`TateShapiroWanted.shapiro` and selects its Shapiro family; the prerequisite is not assumed as a
hypothesis.

Sources: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, §3, p. 79, and
Proposition 1.30, p. 70, https://www.jmilne.org/math/CourseNotes/CFT.pdf (not read; unverified);
J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition,
version 2.3 (May 2020), Chapter I, §6, Proposition (1.6.1), p. 60 (not read; unverified). -/
public theorem_wanted corestriction_after_restriction (k G : Type u) [CommRing k] [Group G]
    [Fintype G] (H : Subgroup G) :
    ∃ hsh : type_of% (TateShapiroWanted.shapiro k G H),
      ∃ res : ∀ n : ℤ, tateCohomologyFunctor (R := k) (G := G) n ⟶
          Rep.resFunctor.{u} H.subtype ⋙ tateCohomologyFunctor (R := k) (G := H) n,
        ∃ cor : ∀ n : ℤ,
            Rep.resFunctor.{u} H.subtype ⋙ tateCohomologyFunctor (R := k) (G := H) n ⟶
              tateCohomologyFunctor (R := k) (G := G) n,
          (∀ (n : ℤ) (A : Rep.{u} k G),
            (res n).app A =
                (tateCohomologyFunctor (R := k) (G := G) n).map
                    ((Rep.resCoindAdjunction k H.subtype).unit.app A) ≫
                  ((hsh.choose n).app (Rep.res H.subtype A)).hom ∧
              (cor n).app A =
                ((hsh.choose n).app (Rep.res H.subtype A)).inv ≫
                  (tateCohomologyFunctor (R := k) (G := G) n).map
                    ((Rep.coindResAdjunction k H).counit.app A)) ∧
          (∀ (n : ℤ) (A : Rep.{u} k G),
            (res n).app A ≫ (cor n).app A =
              H.index • 𝟙 ((tateCohomologyFunctor (R := k) (G := G) n).obj A)) ∧
          (∀ (n : ℤ) (A : Rep.{u} k G),
            (∀ y : (tateCohomologyFunctor (R := k) (G := H) n).obj (Rep.res H.subtype A), y = 0) →
              ∀ x : (tateCohomologyFunctor (R := k) (G := G) n).obj A, H.index • x = 0) ∧
          ∀ (n : ℤ) (A : Rep.{u} k G) (x : (tateCohomologyFunctor (R := k) (G := G) n).obj A),
            Fintype.card G • x = 0

end MathlibExt.RepresentationTheory.TateRestrictionCorestrictionWanted
