/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolTriangleTransport

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry DeligneSymbolModels FourierMukai RelativeDeterminantPairings
open CanonicalKoszulDeterminants AffineDerivedCoefficientModules DerivedCategory
attribute [local instance] HasDerivedCategory.standard

-- The step applies to the actual normalized triangle at any index, including empty tails.
set_option linter.concreteInstances false in
example [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
    [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
    {Z Y : Scheme.{0}} {f : Z ⟶ Y} {m : ℕ} {N : Fin m → Z.Modules}
    {s : ∀ i : Fin m, Γ(N i, ⊤)} {A : FullSectionKoszul N s}
    {K : Type} [Field K] {a : Spec (.of K) ⟶ Y} {P : Presentations f N (.of K) a}
    {M : TotalTermModel K (fun t ↦ (P t).complex)}
    (S : FilteredKoszulSource f N s A (.of K) a P M) (p : ℤ) :
    ∃ b : (S.coefficient p).complex.cochain ≅ (S.coefficient p).complex.cochain,
      S.inclusion p ≫ b.hom = S.inclusion p ∧ b.hom ≫ S.quotient p = S.quotient p ∧
      ∀ i, (homologyFunctor _ i).map ((derivedTilde (.of K)).map (Q.map b.hom)) = 𝟙 _ := by
  obtain ⟨b, h₁, h₂, hb⟩ := S.lift_step S p (𝟙 _) (Iso.refl _) (Iso.refl _)
    (by intro i; erw [Pretriangulated.id_hom₁, Category.id_comp, Iso.hom_inv_id]; simp)
    (by intro i; erw [Pretriangulated.id_hom₃, Category.id_comp, Iso.hom_inv_id]; simp)
  exact ⟨b, by simpa using h₁, by simpa using h₂, fun i ↦ by
    have e := hb i
    erw [Pretriangulated.id_hom₂, Category.id_comp, Iso.hom_inv_id] at e
    simpa using e.symm⟩
