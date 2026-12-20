/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.CoefficientTransformation
public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomologyCriterion
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Local coefficient preservation of cofiber homology

Preservation of the adjacent short complex of one cofiber degree gives its
coefficient homology isomorphism. The construction uses the native cofiber
comparison and the canonical short-complex homology comparison, without asking
the functor to preserve homology of every complex. A faithful coefficient functor
reflects vanishing of these locally preserved cofiber degrees. Applying the
published cofiber criterion then transfers or reflects quasi-isomorphisms from
the actual vanishing cofiber homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (H : C ⥤ D) [H.Additive]
  {A B : ChainComplex C ℤ} (φ : A ⟶ B)

/-- Local left-homology preservation gives the canonical cofiber coefficient homology chart. -/
def homologyCoefficientIso (i : ℤ)
    [H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)] :
    (homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).homology i ≅
      H.obj ((homotopyCofiber φ).homology i) :=
  homologyMapIso (homotopyCofiber.mapHomologicalComplexObjIso φ H).symm i ≪≫
    ((homotopyCofiber φ).sc i).mapHomologyIso H

/-- Vanishing of a locally preserved source cofiber degree implies vanishing after coefficients. -/
theorem isZero_mapped_homology_of_isZero (i : ℤ)
    [H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)]
    (h : IsZero ((homotopyCofiber φ).homology i)) :
    IsZero ((homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).homology i) := by
  have hi : 𝟙 ((homotopyCofiber φ).homology i) = 0 := h.eq_of_src _ _
  have hH : IsZero (H.obj ((homotopyCofiber φ).homology i)) := by
    apply (IsZero.iff_id_eq_zero _).2
    rw [← H.map_id, hi, H.map_zero]
  exact hH.of_iso (homologyCoefficientIso H φ i)

/-- A faithful coefficient functor reflects vanishing of a locally preserved cofiber degree. -/
theorem isZero_homology_of_isZero_mapped [H.Faithful] (i : ℤ)
    [H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)]
    (h : IsZero ((homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).homology i)) :
    IsZero ((homotopyCofiber φ).homology i) := by
  have hH : IsZero (H.obj ((homotopyCofiber φ).homology i)) :=
    h.of_iso (homologyCoefficientIso H φ i).symm
  apply (IsZero.iff_id_eq_zero _).2
  apply H.map_injective
  rw [H.map_id, H.map_zero]
  exact hH.eq_of_src _ _

/-- For a faithful functor, the local cofiber homology chart detects precisely the zero degrees. -/
theorem isZero_mapped_homology_iff [H.Faithful] (i : ℤ)
    [H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)] :
    IsZero ((homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).homology i) ↔
      IsZero ((homotopyCofiber φ).homology i) :=
  ⟨isZero_homology_of_isZero_mapped H φ i, isZero_mapped_homology_of_isZero H φ i⟩

variable [∀ i : ℤ, H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)]

/-- Local preservation in each cofiber degree transfers the acyclic-cofiber criterion. -/
theorem mapped_quasiIso_of_cofiber_acyclic
    (h : ∀ i : ℤ, IsZero ((homotopyCofiber φ).homology i)) :
    QuasiIso ((H.mapHomologicalComplex (.down ℤ)).map φ) := by
  apply quasiIso_of_isZero_cofiber_homology
  intro i
  exact isZero_mapped_homology_of_isZero H φ i (h i)

/-- A faithful locally preserving functor reflects the acyclic-cofiber criterion. -/
theorem quasiIso_of_mapped_cofiber_acyclic [H.Faithful]
    (h : ∀ i : ℤ,
      IsZero ((homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).homology i)) :
    QuasiIso φ := by
  apply quasiIso_of_isZero_cofiber_homology
  intro i
  exact isZero_homology_of_isZero_mapped H φ i (h i)

/-- The locally preserved cofiber degrees are simultaneously acyclic before and after
coefficients. -/
theorem cofiber_acyclic_iff [H.Faithful] :
    (∀ i : ℤ,
      IsZero ((homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).homology i)) ↔
      ∀ i : ℤ, IsZero ((homotopyCofiber φ).homology i) := by
  constructor
  · intro h i
    exact isZero_homology_of_isZero_mapped H φ i (h i)
  · intro h i
    exact isZero_mapped_homology_of_isZero H φ i (h i)

end HomologicalComplex.CofiberCoefficients
