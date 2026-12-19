/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

@[expose] public noncomputable section

universe u

namespace MathlibExt.RepresentationTheory.TateShapiroWanted

open CategoryTheory

open Classical in
/-- **Shapiro's lemma for Tate cohomology.** For a commutative ring `k`, a finite group `G`
and a subgroup `H`, coinduction gives isomorphisms
`sh : tateCohomology (Rep.coind H.subtype A) n ≅ tateCohomology A n`
for every `k`-linear representation `A` of `H` and every integer `n`. They are natural in `A`,
commute with the connecting homomorphisms of short exact sequences, and agree in positive
degrees with `groupCohomology.coindIso` through `TateCohomology.isoGroupCohomology`.
Since `H` has finite index, `Rep.indCoindIso` also identifies coinduction with induction.

Sources: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
electronic edition, version 2.3 (May 2020), Chapter I, §6, Remark after Proposition (1.6.4),
p. 63, https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/;
J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, §3, p. 79,
https://www.jmilne.org/math/CourseNotes/CFT.pdf. -/
public theorem_wanted shapiro (k G : Type u) [CommRing k] [Group G] [Fintype G]
    (H : Subgroup G) :
    ∃ sh : ∀ n : ℤ,
      Rep.coindFunctor.{u} k H.subtype ⋙ tateCohomologyFunctor (R := k) (G := G) n ≅
        tateCohomologyFunctor (R := k) (G := H) n,
      (∀ (S : ShortComplex (Rep.{u} k H)) (hS : S.ShortExact) (n : ℤ),
        TateCohomology.δ (hS.map_of_exact (Rep.coindFunctor k H.subtype)) n ≫
            ((sh (n + 1)).app S.X₁).hom =
          ((sh n).app S.X₃).hom ≫ TateCohomology.δ hS n) ∧
      (∀ (A : Rep.{u} k H) (n : ℕ) [NeZero n],
        ((sh n).app A).hom ≫
            ((TateCohomology.isoGroupCohomology (R := k) (G := H) n).app A).hom =
          ((TateCohomology.isoGroupCohomology (R := k) (G := G) n).app
            (Rep.coind H.subtype A)).hom ≫ (groupCohomology.coindIso A n).hom)

end MathlibExt.RepresentationTheory.TateShapiroWanted
