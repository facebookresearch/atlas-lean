/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.HomologyComparison
public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomologyCriterion

/-!
# A quasi-isomorphism criterion from augmented-total homology

In an abelian category, zero homology of the constructed augmented
total implies that its total augmentation is a quasi-isomorphism.
The signed chain isomorphism supplies zero cofiber homology, and the
cofiber quasi-isomorphism criterion gives the conclusion. The same
criterion applies to the image augmented complex under an additive
coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v u' v'

section Original

variable {C : Type u} [Category.{v} C] [Abelian C]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]

/-- Acyclic augmented-total homology implies a quasi-isomorphism of the total augmentation. -/
theorem quasiIso_totalAugmentation_of_isZero_augmented_homology
    (h : ∀ n : ℤ, IsZero ((augmentedTotal P A ε hε).homology n)) :
    HomologicalComplex.QuasiIso (totalAugmentation P A ε hε) := by
  apply HomologicalComplex.quasiIso_of_isZero_cofiber_homology
  intro n
  exact (isZero_augmented_homology_iff P A ε hε n).mp (h n)

/-- Under the criterion, each total-augmentation homology map is an isomorphism. -/
theorem isIso_totalAugmentation_homologyMap_of_isZero_augmented_homology
    (h : ∀ n : ℤ, IsZero ((augmentedTotal P A ε hε).homology n)) (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap (totalAugmentation P A ε hε) n) := by
  letI := quasiIso_totalAugmentation_of_isZero_augmented_homology P A ε hε h
  exact (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap
    (totalAugmentation P A ε hε) n).mp inferInstance

end Original

section Coefficients

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]
  (H : C ⥤ D) [H.Additive]

/-- Acyclicity of the image augmented complex implies a quasi-isomorphism after coefficients. -/
theorem quasiIso_mappedAugmentation_of_isZero_coefficient_augmented_homology
    (h : ∀ n : ℤ, IsZero (((H.mapHomologicalComplex (ComplexShape.down ℤ)).obj
      (augmentedTotal P A ε hε)).homology n)) :
    HomologicalComplex.QuasiIso (mappedAugmentation P A ε hε H) := by
  apply HomologicalComplex.quasiIso_of_isZero_cofiber_homology
  intro n
  exact (isZero_coefficient_augmented_homology_iff
    (P := P) (A := A) (ε := ε) (hε := hε) H n).mp (h n)

end Coefficients

end HomologicalComplex₂.NatRowAugmentation
