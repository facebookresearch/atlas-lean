/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGInductionUnitQuasiIso

/-! # Units of induction and Hom complexes from cofibrant DG modules -/

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGModuleAcyclicHom
open MathlibExt.CategoryTheory.DGInductionUnitQuasiIso

universe u

variable {k : Type u} [CommRing k] {C D : DGCat k}

-- A representable module is cofibrant, so its Hom complex into an acyclic module is acyclic.
example (X : C) {K : RightModule k C} (hK : Acyclic K) :
    (dgHomComplex k (⟨dgRepresentable k X⟩ : RightModule k C) K).Acyclic :=
  acyclic_dgHomComplex (isCofibrantModule_dgRepresentable X) hK

-- An acyclic cofibrant module is contractible.
example {M : RightModule k C} (hM : IsCofibrantModule M) (h : Acyclic M) :
    dgId k M ∈ dgBoundaries k M M := by
  obtain ⟨b, hb⟩ := (CochainComplex.acyclic_iff_exists_d_eq _).1 (acyclic_dgHomComplex hM h)
    (-1) 0 1 (by norm_num) (by norm_num) (dgId k M) (dgDifferential_dgId k M)
  exact (mem_dgBoundaries k).2 ⟨b, hb⟩

-- Along a quasi-equivalence the unit is a quasi-isomorphism at every object.
example {f : C ⟶ D} (hf : EnrichedFunctor.IsQuasiEquivalence f) {R : RestrictionModel f}
    (E : ExtensionModel f R) (M : DGDerivedModules k C) (z : C) :
    QuasiIso (moduleComponent (ofCycle (E.unit M) (E.unit_closed M)) (op z)) :=
  quasiIso_moduleComponent_unit E M z fun y => (quasiIso_iff _).2 fun n =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).2 (EnrichedFunctor.IsQuasiFullyFaithful.isIso_homologyMap
      (EnrichedFunctor.IsQuasiEquivalence.isQuasiFullyFaithful hf) z y n)
