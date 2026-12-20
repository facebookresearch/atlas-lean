/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.ChainNaturality
public import MathlibExt.Algebra.Homology.AugmentedRows.CoefficientChainIso
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Homology of the augmented-total cofiber comparison

The signed chain isomorphism induces an isomorphism on each homology
object. It transports zero and nonzero homology and is natural under
compatible augmentation squares. Additive coefficient charts likewise
identify homology of the image augmented complex with homology of the
cofiber of the mapped augmentation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [CategoryWithHomology C]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]

/-- The signed chain comparison identifies each augmented-total and cofiber homology object. -/
def homologyIso (n : ℤ) :
    (augmentedTotal P A ε hε).homology n ≅ (totalCofiber P A ε hε).homology n :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.down ℤ) n).mapIso
    (chainIso P A ε hε)

/-- The forward homology comparison is the homology map of the signed chain comparison. -/
@[simp]
theorem homologyIso_hom (n : ℤ) :
    (homologyIso P A ε hε n).hom =
      HomologicalComplex.homologyMap (chainIso P A ε hε).hom n := rfl

/-- The inverse homology comparison is the homology map of the inverse chain comparison. -/
@[simp]
theorem homologyIso_inv (n : ℤ) :
    (homologyIso P A ε hε n).inv =
      HomologicalComplex.homologyMap (chainIso P A ε hε).inv n := rfl

/-- Augmented-total homology is zero exactly when the corresponding cofiber homology is zero. -/
theorem isZero_augmented_homology_iff (n : ℤ) :
    IsZero ((augmentedTotal P A ε hε).homology n) ↔
      IsZero ((totalCofiber P A ε hε).homology n) :=
  ⟨fun h => h.of_iso (homologyIso P A ε hε n).symm,
    fun h => h.of_iso (homologyIso P A ε hε n)⟩

/-- A nonzero cofiber homology object gives a nonzero augmented-total homology object. -/
theorem nonzero_augmented_homology_of_cofiber (n : ℤ)
    (h : ¬ IsZero ((totalCofiber P A ε hε).homology n)) :
    ¬ IsZero ((augmentedTotal P A ε hε).homology n) := by
  intro h'
  exact h ((isZero_augmented_homology_iff P A ε hε n).mp h')

variable {P A ε hε}
  {Q : ChainComplex (ChainComplex C ℤ) ℕ} {B : ChainComplex C ℤ}
  {δ : Q.X 0 ⟶ B} {hδ : Q.d 1 0 ≫ δ = 0}
  [(originalBicomplex Q).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal Q).X (n - 1)) (B.X n)]

/-- The homology comparisons are natural under compatible augmentation squares. -/
@[reassoc]
theorem homologyIso_hom_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    HomologicalComplex.homologyMap
        (augmentedTotalMap (hε := hε) (hδ := hδ) u v w) n ≫
      (homologyIso Q B δ hδ n).hom =
        (homologyIso P A ε hε n).hom ≫
          HomologicalComplex.homologyMap (cofiberMap (hε := hε) (hδ := hδ) u v w) n := by
  have h := congrArg
    (fun f => (HomologicalComplex.homologyFunctor C (ComplexShape.down ℤ) n).map f)
    (chainIso_hom_naturality u v w)
  simpa only [Functor.map_comp, homologyIso_hom] using h

variable {P A ε hε}
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [CategoryWithHomology D]
  (H : C ⥤ D) [H.Additive]

/-- The coefficient chain comparison induces a homology isomorphism of the image complex. -/
def coefficientHomologyIso (n : ℤ) :
    ((H.mapHomologicalComplex (ComplexShape.down ℤ)).obj
      (augmentedTotal P A ε hε)).homology n ≅
        (mappedCofiber P A ε hε H).homology n :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.down ℤ) n).mapIso
    (coefficientChainIso P A ε hε H)

/-- The image augmented complex is acyclic in a degree exactly when the mapped cofiber is. -/
theorem isZero_coefficient_augmented_homology_iff (n : ℤ) :
    IsZero (((H.mapHomologicalComplex (ComplexShape.down ℤ)).obj
      (augmentedTotal P A ε hε)).homology n) ↔
        IsZero ((mappedCofiber P A ε hε H).homology n) :=
  ⟨fun h => h.of_iso (coefficientHomologyIso (P := P) (A := A) (ε := ε) (hε := hε) H n).symm,
    fun h => h.of_iso (coefficientHomologyIso (P := P) (A := A) (ε := ε) (hε := hε) H n)⟩

end HomologicalComplex₂.NatRowAugmentation
