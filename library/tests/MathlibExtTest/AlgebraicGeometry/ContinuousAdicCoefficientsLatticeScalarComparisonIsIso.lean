/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.ContinuousAdicCoefficientsLatticeScalarComparisonIsIso

/-!
# Sectionwise consequences of the lattice scalar comparison
-/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ContinuousAdicCoefficients
open WantedExt.AlgebraicGeometry.ContinuousAdicCoefficients

universe u

section

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  (a : R) [IsLocalization.Away a S]
  (V : Type (u + 1)) [TopologicalSpace V] [AddCommGroup V] [Module S V]
  [IsTopologicalAddGroup V] [ContinuousConstSMul S V]
  (L : Submodule R (restrictedVector R S V)) [Module.Finite R L]
  (hopen : IsOpen (L : Set (restrictedVector R S V)))
  (hfull : ∀ v : V, ∃ n : ℕ, (algebraMap R S a) ^ n • v ∈ L)
  (X : Scheme.{u}) (U : X.ProEtᵒᵖ)

example (s : (continuousModuleSheaf S V X).obj.obj U) :
    ∃! t, (latticeScalarComparison R S V L X).hom.app U t = s := by
  let := latticeScalarComparison_isIso R S a V L hopen hfull X
  let : IsIso (latticeScalarComparison R S V L X).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map (latticeScalarComparison R S V L X)))
  have h := (ConcreteCategory.isIso_iff_bijective
    ((latticeScalarComparison R S V L X).hom.app U)).mp inferInstance
  obtain ⟨t, ht⟩ := h.surjective s
  exact ⟨t, ht, fun t' ht' ↦ h.injective (ht'.trans ht.symm)⟩

end
