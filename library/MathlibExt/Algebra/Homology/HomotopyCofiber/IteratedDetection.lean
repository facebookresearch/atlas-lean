/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.IteratedCoefficients

/-!
# Two-stage local detection of cofiber acyclicity

The inner and outer coefficient functors preserve the adjacent short complex of
their respective actual cofiber in each relevant degree. This local data transfers
acyclicity through both stages. If both functors are faithful, it also reflects
acyclicity back to the original cofiber. The published acyclic-cofiber criterion
then gives quasi-isomorphisms in either direction. The outer preservation
assumption refers to the actual inner mapped cofiber, not an identified image.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : C ⥤ D) [H.Additive] (J : D ⥤ E) [J.Additive]
  {A B : ChainComplex C ℤ} (φ : A ⟶ B)

/-- Local cofiber preservation at the two actual stages transfers one zero homology degree. -/
theorem iterated_isZero_homology_of_source (i : ℤ)
    [H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)]
    [J.PreservesLeftHomologyOf
      ((homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).sc i)]
    (h : IsZero ((homotopyCofiber φ).homology i)) :
    IsZero ((homotopyCofiber ((J.mapHomologicalComplex (.down ℤ)).map
      ((H.mapHomologicalComplex (.down ℤ)).map φ))).homology i) :=
  isZero_mapped_homology_of_isZero J ((H.mapHomologicalComplex (.down ℤ)).map φ) i
    (isZero_mapped_homology_of_isZero H φ i h)

/-- Faithfulness at both locally preserving stages reflects one zero cofiber degree. -/
theorem source_isZero_homology_of_iterated [H.Faithful] [J.Faithful] (i : ℤ)
    [H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)]
    [J.PreservesLeftHomologyOf
      ((homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).sc i)]
    (h : IsZero ((homotopyCofiber ((J.mapHomologicalComplex (.down ℤ)).map
      ((H.mapHomologicalComplex (.down ℤ)).map φ))).homology i)) :
    IsZero ((homotopyCofiber φ).homology i) :=
  isZero_homology_of_isZero_mapped H φ i
    (isZero_homology_of_isZero_mapped J ((H.mapHomologicalComplex (.down ℤ)).map φ) i h)

/-- The iterated cofiber chart detects zero degrees under two faithful coefficient stages. -/
theorem iterated_isZero_homology_iff [H.Faithful] [J.Faithful] (i : ℤ)
    [H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)]
    [J.PreservesLeftHomologyOf
      ((homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).sc i)] :
    IsZero ((homotopyCofiber ((J.mapHomologicalComplex (.down ℤ)).map
      ((H.mapHomologicalComplex (.down ℤ)).map φ))).homology i) ↔
      IsZero ((homotopyCofiber φ).homology i) :=
  ⟨source_isZero_homology_of_iterated H J φ i, iterated_isZero_homology_of_source H J φ i⟩

variable [∀ i : ℤ, H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)]
  [∀ i : ℤ, J.PreservesLeftHomologyOf
    ((homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).sc i)]

/-- Two-stage local preservation transfers the original acyclic-cofiber quasi-isomorphism
criterion. -/
theorem iterated_quasiIso_of_source_cofiber_acyclic
    (h : ∀ i : ℤ, IsZero ((homotopyCofiber φ).homology i)) :
    QuasiIso ((J.mapHomologicalComplex (.down ℤ)).map
      ((H.mapHomologicalComplex (.down ℤ)).map φ)) := by
  apply quasiIso_of_isZero_cofiber_homology
  intro i
  exact iterated_isZero_homology_of_source H J φ i (h i)

/-- Two faithful locally preserving stages reflect the acyclic-cofiber criterion to the source. -/
theorem source_quasiIso_of_iterated_cofiber_acyclic [H.Faithful] [J.Faithful]
    (h : ∀ i : ℤ, IsZero ((homotopyCofiber ((J.mapHomologicalComplex (.down ℤ)).map
      ((H.mapHomologicalComplex (.down ℤ)).map φ))).homology i)) :
    QuasiIso φ := by
  apply quasiIso_of_isZero_cofiber_homology
  intro i
  exact source_isZero_homology_of_iterated H J φ i (h i)

end HomologicalComplex.CofiberCoefficients
