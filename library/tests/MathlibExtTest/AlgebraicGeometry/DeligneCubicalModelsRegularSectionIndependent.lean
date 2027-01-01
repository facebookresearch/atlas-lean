/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DeligneCubicalModelsRegularSectionIndependent

/-!
# Tests for the independence of the canonical regular section

Two canonical regular sections with the same sources, line bundle and tuple of sections may be
normalized over different dense open subsets of the base. The tests check the consequences of
`WantedExt.AlgebraicGeometry.DeligneCubicalModels.regularSection_independent` for their global
sections, for the affine normalization of one section over the open subset of the other, for the
canonical evaluations at a common point over any ring, and for a relative curve over `Spec ℤ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.DeligneCubicalModelsRegularSectionIndependent

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open RelativeDeterminantPairings GlobalBoundedDeterminantModels GenericSectionMaps
open DeligneSymbolModels OpenDeligneSymbolSources
open WantedExt.AlgebraicGeometry.DeligneCubicalModels

variable (pullbacks : FourierMukai.HasDerivedPullbacks.{0})
  (pushforwards : FourierMukai.HasDerivedPushforwards.{0})
  (scalars : AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0})
  (exact_tilde : ∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R))
  (projective : ∀ R : CommRingCat.{0}, BoundedProjectiveDeterminants.ProjectiveSources R)

/-- All canonical regular sections of one tuple have the same global section. -/
example {X Y : Scheme.{0}} (I : DeterminantSources) (f : X ⟶ Y) (n : ℕ)
    (L : Fin (n + 1) → X.Modules)
    (P : ∀ (R : CommRingCat.{0}) (a : Spec R ⟶ Y), Presentations f L R a)
    (D : DeligneLine I f n L P) (s : StrongRegularTuple f n L) :
    (Set.range fun S : CanonicalRegularSection I f n L P D s ↦ S.sectionValue).Subsingleton := by
  rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩
  exact regularSection_independent I f n S.scope L P D s S T

/-- The global section of `S` has the affine normalization of `T` over the open subset of `T`, which
need not be contained in that of `S`. -/
example {X Y : Scheme.{0}} (I : DeterminantSources) (f : X ⟶ Y) (n : ℕ)
    (L : Fin (n + 1) → X.Modules)
    (P : ∀ (R : CommRingCat.{0}) (a : Spec R ⟶ Y), Presentations f L R a)
    (D : DeligneLine I f n L P) (s : StrongRegularTuple f n L)
    (S T : CanonicalRegularSection I f n L P D s) (R : CommRingCat.{0})
    (r : Spec R ⟶ T.generatorDomain.toScheme) :
    (D.affine R (r ≫ T.generatorDomain.ι)).hom.app ⊤
      (localPullbackSection (r ≫ T.generatorDomain.ι) D.line ⊤ ⊤ (by simp) S.sectionValue) =
      (tilde.isoTop (R := R) (localPairing (P R (r ≫ T.generatorDomain.ι)))).hom
        (T.generator.canonical R r).value := by
  rw [regularSection_independent I f n S.scope L P D s S T]
  exact T.affineNormalized R r

/-- At a point of both open subsets, over any ring, the two canonical evaluations are equal. -/
example {X Y : Scheme.{0}} (I : DeterminantSources) (f : X ⟶ Y) (n : ℕ)
    (L : Fin (n + 1) → X.Modules)
    (P : ∀ (R : CommRingCat.{0}) (a : Spec R ⟶ Y), Presentations f L R a)
    (D : DeligneLine I f n L P) (s : StrongRegularTuple f n L)
    (S T : CanonicalRegularSection I f n L P D s) (R : CommRingCat.{0}) (a : Spec R ⟶ Y)
    (r : Spec R ⟶ S.generatorDomain.toScheme) (hr : r ≫ S.generatorDomain.ι = a)
    (q : Spec R ⟶ T.generatorDomain.toScheme) (hq : q ≫ T.generatorDomain.ι = a) :
    HEq (S.generator.canonical R r).value (T.generator.canonical R q).value := by
  have key (C : CanonicalRegularSection I f n L P D s) (p : Spec R ⟶ C.generatorDomain.toScheme)
      (hp : p ≫ C.generatorDomain.ι = a) : ∃ v : localPairing (P R a),
        HEq v (C.generator.canonical R p).value ∧ (D.affine R a).hom.app ⊤
          (localPullbackSection a D.line ⊤ ⊤ (by simp) C.sectionValue) =
            (tilde.isoTop (R := R) (localPairing (P R a))).hom v := by
    subst hp
    exact ⟨_, HEq.rfl, C.affineNormalized R p⟩
  obtain ⟨u, hu, eu⟩ := key S r hr
  obtain ⟨v, hv, ev⟩ := key T q hq
  rw [regularSection_independent I f n S.scope L P D s S T] at eu
  obtain rfl : u = v := (ConcreteCategory.bijective_of_isIso
    (tilde.isoTop (R := R) (localPairing (P R a))).hom).injective (eu.symm.trans ev)
  exact hu.symm.trans hv

/-- For a relative curve over `Spec ℤ` and two sheaves with a regular pair of sections, the
canonical regular sections restrict to the same section over every open subset of the base. -/
example {X : Scheme.{0}} (I : DeterminantSources) (f : X ⟶ Spec (CommRingCat.of ℤ))
    (L M : X.Modules)
    (P : ∀ (R : CommRingCat.{0}) (a : Spec R ⟶ Spec (CommRingCat.of ℤ)),
      Presentations f ![L, M] R a)
    (D : DeligneLine I f 1 ![L, M] P) (s : StrongRegularTuple f 1 ![L, M])
    (S T : CanonicalRegularSection I f 1 ![L, M] P D s) (U : (Spec (CommRingCat.of ℤ)).Opens) :
    D.line.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op S.sectionValue =
      D.line.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op T.sectionValue := by
  rw [regularSection_independent I f 1 S.scope ![L, M] P D s S T]

end MathlibExtTest.AlgebraicGeometry.DeligneCubicalModelsRegularSectionIndependent
