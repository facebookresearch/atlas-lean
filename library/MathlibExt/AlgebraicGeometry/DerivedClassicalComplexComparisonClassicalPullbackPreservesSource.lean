/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
import MathlibExt.AlgebraicGeometry.PerfectComplexNegativeFibreExt
import MathlibExt.AlgebraicGeometry.SpaceFamilyModuleStalks
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Classical pullback preserves the source conditions

For a map `f : A ⟶ B` of commutative rings, the derived inverse image of small étale module
complexes along `Spec f` preserves the two conditions that cut out the classical complexes fibre:
an isomorphism with the associated sheaf complex of a bounded complex of finite projective modules,
and the vanishing of negative self-Ext after every field-valued base change.

References for the two conditions: Toën--Vaquié math/0503269v5 §3.1 pp36--37 (not read;
unverified); Stacks 0DLD/0DLE (not read; unverified). Source: derived here.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open MathlibExt.AlgebraicGeometry.PerfectComplexNegativeFibreExt
open MathlibExt.AlgebraicGeometry.SpaceFamily
open scoped TensorProduct

universe u

namespace MathlibExt.AlgebraicGeometry.ClassicalPullbackPreservesSource

/-- The base change of a strict perfect complex. -/
private noncomputable def baseChange {A B : CommRingCat.{u}} (f : A ⟶ B)
    (P : StrictPerfectComplex A) : StrictPerfectComplex B where
  complex := ((ModuleCat.extendScalars f.hom).mapHomologicalComplex (.up ℤ)).obj P.complex
  lower := P.lower
  upper := P.upper
  outside n hn := (ModuleCat.extendScalars f.hom).map_isZero (P.outside n hn)
  finite n := by
    let := f.hom.toAlgebra
    have := P.finite n
    exact inferInstanceAs (Module.Finite B (B ⊗[A] P.complex.X n))
  projective n := by
    let := f.hom.toAlgebra
    have := P.projective n
    exact inferInstanceAs (Module.Projective B (B ⊗[A] P.complex.X n))

end MathlibExt.AlgebraicGeometry.ClassicalPullbackPreservesSource

open MathlibExt.AlgebraicGeometry.ClassicalPullbackPreservesSource

attribute [local instance] HasDerivedCategory.standard

/-- The source field-Ext condition is preserved by this actual derived inverse image. -/
public theorem classical_pullback_preserves_source
    (O : ∀ X : Scheme.{u}, EtaleStructureSource X) (L : EtalePullbackSystem O)
    (A B : CommRingCat.{u}) (f : A ⟶ B)
    (J : AffineEtaleModuleSource O A) (J' : AffineEtaleModuleSource O B) :
  ClassicalPullbackSource L f J J' := by
  refine ⟨fun E ⟨hP, hE⟩ ↦ ⟨?_, fun K _ g i hi ↦
    subsingleton_derivedPullback_of_hasNoNegativeFibreExt hP hE (Spec.map f) _ i hi⟩⟩
  obtain ⟨P, ⟨e⟩⟩ := hP
  obtain ⟨a⟩ := raw_affine L J J' f
  let F := etaleDerivedPullback (L.derived (Spec.map f))
  let ε := etaleDerivedPullbackCounit (L.derived (Spec.map f))
  have : IsIso (ε.app (associatedEtaleComplex J P.complex)) :=
    (schemeTests O (Spec A)).counit_iso _ (scheme_good L (Spec.map f)) ε _
      (Affine.affine_good J P.complex ⟨P.upper, fun i hi ↦ P.outside i (.inr hi)⟩ fun i ↦
        have := P.projective i
        inferInstance)
      (inst := inferInstanceAs (F.IsLeftDerivedFunctor ε (HomologicalComplex.quasiIso _ (.up ℤ))))
  let c := asIso (ε.app (associatedEtaleComplex J P.complex))
  exact ⟨baseChange f P, ⟨F.mapIso e ≪≫ c ≪≫
    DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex a (.up ℤ)).app P.complex)⟩⟩
