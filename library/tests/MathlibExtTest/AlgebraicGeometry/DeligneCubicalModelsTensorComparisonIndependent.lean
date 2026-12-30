/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DeligneCubicalModelsTensorComparisonIndependent

/-!
# Tests for the uniqueness of the normalized tensor comparison

For two tensor comparisons of the same three faces, the tests check the consequences of
`WantedExt.AlgebraicGeometry.DeligneCubicalModels.tensorComparison_independent` in each situation in
which a comparison is used: on a chart with free bases of the common cube, across the localization
`ℤ ⟶ ℤ[1/2]`, over `Spec ℤ` for a relative curve without any choice of bases, and in the fraction
step for a rational section.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.DeligneCubicalModelsTensorComparisonIndependent

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries RelativeDeterminantPairings GlobalBoundedDeterminantModels
open DeligneSymbolModels DeligneCubicalModels CanonicalKoszulDeterminants
open WantedExt.AlgebraicGeometry.DeligneCubicalModels
open scoped TensorProduct

variable (pullbacks : FourierMukai.HasDerivedPullbacks.{0})
  (pushforwards : FourierMukai.HasDerivedPushforwards.{0})
  (scalars : AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0})
  (exact_tilde : ∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R))
  (projective : ∀ R : CommRingCat.{0}, BoundedProjectiveDeterminants.ProjectiveSources R)

/-- On a chart with free bases of the common cube, the generator formula of one comparison
computes every other comparison. -/
example {X Y : Scheme.{0}} (I : DeterminantSources) (f : X ⟶ Y) (n : ℕ) (C : CubicalSources I f n)
    (N : Fin (n + 1) → X.Modules) (j : Fin (n + 1)) (B A : X.Modules)
    (e : CurvePositivity.moduleTensor X (N j) B ≅ A)
    (S T : TensorComparisonSources I f n C N j B A e)
    (R : CommRingCat.{0}) (a : Spec R ⟶ Y)
    (P : ∀ face : Fin 3, Presentations f (splitFaceLines n N j B A face) R a)
    (Q : Presentations f (splitCubeLines n N B) R a) (O : TensorOriginSources n N j B A e)
    (F : (AffineDerivedCoefficientModules.derivedTilde R).FullyFaithful)
    (V : FreeSubsetBases R (fun t ↦ (Q t).complex)) :
    let v := fun face : Fin 3 ↦
      (pairingSamePresentation I (tensorSharedPresentations f n Q O face) (P face) F).hom
        (pairingVector R (fun t ↦ (tensorSharedPresentations f n Q O face t).complex)
          (tensorSharedBases f n Q O V face) (subsets (n + 1)))
    (C.cube (splitCubeLines n N B) T.cubeLine R a Q).hom
      (pairingVector R (fun t ↦ (Q t).complex) V (subsets (n + 2))) •
        (S.comparison R a P).hom (v 0 ⊗ₜ[R] v 1) = v 2 := by
  rw [tensorComparison_independent I f n C N j B A e S T R a P]
  exact T.normalized R a P Q O F V

/-- The scalar square along `ℤ ⟶ ℤ[1/2]` commutes with one comparison over `ℤ` and another one over
`ℤ[1/2]`. -/
example {X Y : Scheme.{0}} (I : DeterminantSources) (f : X ⟶ Y) (n : ℕ) (C : CubicalSources I f n)
    (N : Fin (n + 1) → X.Modules) (j : Fin (n + 1)) (B A : X.Modules)
    (e : CurvePositivity.moduleTensor X (N j) B ≅ A)
    (S T : TensorComparisonSources I f n C N j B A e)
    (a : Spec (CommRingCat.of ℤ) ⟶ Y)
    (P : ∀ face : Fin 3, Presentations f (splitFaceLines n N j B A face) _ a) :
    let g : CommRingCat.of ℤ ⟶ CommRingCat.of (Localization.Away (2 : ℤ)) :=
      CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ)))
    ∀ (Q : ∀ face : Fin 3, Presentations f (splitFaceLines n N j B A face) _ (Spec.map g ≫ a))
      (H : DeterminantPullbackCoherence.Coherence.{0})
      (D : AffineDerivedCoefficientModules.DerivedComparison g)
      (F : (AffineDerivedCoefficientModules.derivedTilde
        (CommRingCat.of (Localization.Away (2 : ℤ)))).FullyFaithful)
      (U : DeterminantScalarTensorModels.ScalarTensorSources g),
      (U.tensor (localPairing (P 0)) (localPairing (P 1))).hom ≫
        (tensorIso
          (pairingTransition I f (splitFaceLines n N j B A 0) g a _ rfl (P 0) (Q 0) H D F U)
          (pairingTransition I f (splitFaceLines n N j B A 1) g a _ rfl (P 1) (Q 1) H D F U)).hom ≫
          (T.comparison _ _ Q).hom =
        (ModuleCat.extendScalars g.hom).map (S.comparison _ a P).hom ≫
          (pairingTransition I f (splitFaceLines n N j B A 2) g a _ rfl (P 2) (Q 2) H D F
            U).hom := by
  intro g Q H D F U
  rw [← tensorComparison_independent I f n C N j B A e S T _ _ Q]
  exact S.scalar g a _ rfl P Q H D F U

/-- For a relative curve over `Spec ℤ` and the replacement of the second of two sheaves, two
comparisons differ by the identity automorphism of the pairing of the third face. -/
example {X : Scheme.{0}} (I : DeterminantSources) (f : X ⟶ Spec (CommRingCat.of ℤ))
    (C : CubicalSources I f 1) (L M B : X.Modules)
    (S T : TensorComparisonSources I f 1 C ![L, M] 1 B (CurvePositivity.moduleTensor X M B)
      (Iso.refl _))
    (P : ∀ face : Fin 3, Presentations f
      (splitFaceLines 1 ![L, M] 1 B (CurvePositivity.moduleTensor X M B) face) _ (𝟙 _)) :
    (S.comparison _ _ P).symm ≪≫ T.comparison _ _ P = Iso.refl _ := by
  rw [tensorComparison_independent I f 1 C ![L, M] 1 B _ (Iso.refl _) S T]
  exact Iso.symm_self_id _

/-- In the fraction step for a rational section of `N j`, the normalization of the three generators
does not depend on the comparison. -/
example {X Y : Scheme.{0}} (I : DeterminantSources) (f : X ⟶ Y) (n : ℕ) (C : CubicalSources I f n)
    (N : Fin (n + 1) → X.Modules) (j : Fin (n + 1)) (q : RationalSection (N j))
    (F : CartierFraction (N j) q)
    (S T : TensorComparisonSources I f n C N j F.negativeLine F.positiveLine F.comparison)
    (R : CommRingCat.{0}) (a : Spec R ⟶ Y)
    (P : ∀ face : Fin 3,
      Presentations f (splitFaceLines n N j F.negativeLine F.positiveLine face) R a)
    (b : ∀ face : Fin 3, Module.Basis Unit R (localPairing (P face))) :
    (S.comparison R a P).hom (b 0 () ⊗ₜ[R] b 1 ()) = b 2 () ↔
      (T.comparison R a P).hom (b 0 () ⊗ₜ[R] b 1 ()) = b 2 () := by
  rw [tensorComparison_independent I f n C N j _ _ F.comparison S T]

end MathlibExtTest.AlgebraicGeometry.DeligneCubicalModelsTensorComparisonIndependent
