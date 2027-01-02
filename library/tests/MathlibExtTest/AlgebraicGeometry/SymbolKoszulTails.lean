/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolKoszulTails

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry DeligneSymbolModels FourierMukai RelativeDeterminantPairings
open CanonicalKoszulDeterminants AffineDerivedCoefficientModules DerivedCategory
attribute [local instance] HasDerivedCategory.standard

-- The induction step only needs the specified comparison on the graded quotient.
set_option linter.concreteInstances false in
example [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
    [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
    {Z Y : Scheme.{0}} {f : Z ⟶ Y} {m : ℕ} {N : Fin m → Z.Modules}
    {s : ∀ i : Fin m, Γ(N i, ⊤)} {A B : FullSectionKoszul N s}
    {K : Type} [Field K] {a : Spec (.of K) ⟶ Y} {P : Presentations f N (.of K) a}
    {M M' : TotalTermModel K (fun t ↦ (P t).complex)}
    (S : FilteredKoszulSource f N s A (.of K) a P M)
    (T : FilteredKoszulSource f N s B (.of K) a P M')
    (e : (S.coefficient 1).complex.cochain ≅ (T.coefficient 1).complex.cochain)
    (g : (S.gradedCoefficient 0).complex.cochain ≅ (T.gradedCoefficient 0).complex.cochain)
    (he : S.Realizes T 1 e)
    (hg : (derivedTilde (.of K)).map (Q.map g.hom) ≫ (T.gradedComparison 0).hom =
      (S.gradedComparison 0).hom ≫ (derivedPushforward f ⋙ derivedPullback a).map
        ((DerivedCategory.singleFunctor Z.Modules 0).map ((A.comparison B).hom.f 0))) :
    ∃ d, S.Realizes T 0 d := by
  obtain ⟨d, _, _, hd⟩ := S.lift_tail T 0 e g he hg
  exact ⟨d, hd⟩
