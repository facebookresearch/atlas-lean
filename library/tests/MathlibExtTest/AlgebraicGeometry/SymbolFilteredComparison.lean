/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolFilteredComparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry DeligneSymbolModels FourierMukai RelativeDeterminantPairings
open CanonicalKoszulDeterminants AffineDerivedCoefficientModules DerivedCategory
attribute [local instance] HasDerivedCategory.standard

-- The determinant calculation also applies to the lowest subset degree.
set_option linter.concreteInstances false in
example [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
    [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
    {Z Y : Scheme.{0}} {f : Z ⟶ Y} {m : ℕ} {N : Fin m → Z.Modules}
    {s : ∀ i : Fin m, Γ(N i, ⊤)} {A B : FullSectionKoszul N s}
    {K : Type} [Field K] {a : Spec (.of K) ⟶ Y} {P : Presentations f N (.of K) a}
    {M M' : TotalTermModel K (fun t ↦ (P t).complex)}
    (S : FilteredKoszulSource f N s A (.of K) a P M)
    (T : FilteredKoszulSource f N s B (.of K) a P M') :
    ∃ e : M.complex.cochain ≅ M'.complex.cochain,
      LinearMap.det (e.hom.f (-m) ≫ eqToHom
        ((M'.terms (-m)).trans (M.terms (-m)).symm)).hom = 1 := by
  obtain ⟨e, he⟩ := S.comparison_det_one T
  exact ⟨e, he _⟩
