/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolGradedKoszul

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry DeligneSymbolModels FourierMukai RelativeDeterminantPairings
open CanonicalKoszulDeterminants AffineDerivedCoefficientModules DerivedCategory
attribute [local instance] HasDerivedCategory.standard

-- The graded comparison supplies the last input for lifting a prescribed tail.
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
    (he : S.Realizes T 1 e) :
    ∃ d, S.Realizes T 0 d ∧
        d.hom ≫ T.quotient 0 = S.quotient 0 ≫ (S.gradedIso T 0).hom := by
  obtain ⟨d, _, h, hd⟩ :=
    S.lift_tail T 0 e (S.gradedIso T 0) he (S.graded_comparison T 0)
  exact ⟨d, hd, h⟩
