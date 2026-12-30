/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FieldEtaleRefinement
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Exactness of direct image over a finite field extension

The pointed refinements lift sections of every epimorphism. Direct image is
left exact as a right adjoint, so its termwise application preserves homology.
The resulting derived unit is invertible on arbitrary unbounded complexes.
-/

set_option backward.isDefEq.respectTransparency false
public section

namespace MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.Opposite
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.SmallEtaleTateRestriction
open MathlibExt.AlgebraicGeometry.SmallEtaleDerivedCohomology

attribute [local instance] HasDerivedCategory.standard

variable (k L : Type) [Field k] [Field L] [Algebra k L] [Module.Finite k L]
  [(baseChange (Spec.algebraMap k L)).IsContinuous (Spec (.of k)).smallEtaleTopology
    (Spec (.of L)).smallEtaleTopology]

/-- For a finite field extension L/k with continuous small étale base change,
the direct image of coefficient sheaves preserves epimorphisms. -/
theorem fieldPushPreservesEpis :
    (pushforward (Spec.algebraMap k L)).PreservesEpimorphisms where
  preserves {F G} g _ := by
    rw [← Sheaf.isLocallySurjective_iff_epi' _]
    constructor
    intro U x
    let f := Spec.algebraMap k L
    let R := Presheaf.imageSieve ((pushforward f).map g).hom (U := U) x
    have h (y : U.left) : ∃ (V : (Spec (.of k)).Etale) (a : V ⟶ U),
        y ∈ Set.range a.left ∧ R.arrows a := by
      obtain ⟨Ω, _, _, z, hz⟩ := geometricPointAbove _ y
      let : Algebra k Ω := (Spec.preimage (z ≫ U.hom)).hom.toAlgebra
      let t : GeometricLift (Spec.algebraMap k Ω) U :=
        Over.homMk z (Spec.map_preimage (z ≫ U.hom)).symm
      obtain ⟨V, a, v, hv, w, hw⟩ := fieldEpiLift t g x
      refine ⟨V, a, ⟨v default, ?_⟩, w, hw⟩
      exact (congrArg (fun q : Spec (.of Ω) ⟶ U.left => q default) hv).trans hz
    choose V a ha hr using h
    apply (Spec (.of k)).smallEtaleTopology.superset_covering (S := Sieve.ofArrows V a)
    · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
      exact hr
    · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      exact Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ⟨y, ha y⟩

/-- For a finite field extension L/k with continuous small étale base change
and a derived direct image on coefficient complexes, the derived unit is an
isomorphism. This uses `Functor.preservesHomology_of_preservesEpis_and_kernels`
and `Functor.isIso_of_isRightDerivedFunctor_of_inverts`. -/
theorem fieldPushUnitIso [HasDerivedPushforward (Spec.algebraMap k L)] :
    IsIso (pushUnit (Spec.algebraMap k L)) := by
  let f := Spec.algebraMap k L
  have := fieldPushPreservesEpis k L
  have hker : ∀ {X Y : Coefficients (Spec (.of L))} (g : X ⟶ Y),
      PreservesLimit (parallelPair g 0) (pushforward f) := by
    intro X Y g
    infer_instance
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (pushforward f)
  have hinv : (quasiIso (Spec (.of L))).IsInvertedBy (pushSource f) := by
    intro A B g hg
    have : QuasiIso g := hg
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _
      (((pushforward f).mapHomologicalComplex (.up ℤ)).map g)).mpr inferInstance
  exact Functor.isIso_of_isRightDerivedFunctor_of_inverts
    ((pushSource f).totalRightDerived DerivedCategory.Q (quasiIso (Spec (.of L))))
    ((pushSource f).totalRightDerivedUnit DerivedCategory.Q (quasiIso (Spec (.of L)))) hinv

end MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
