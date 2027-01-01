/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.Morphisms

/-!
# Coefficient transport of augmented rows

An additive functor maps the augmentation boundary condition to the
boundary condition for the mapped rows. Applying coefficients to the
augmented rows is isomorphic to augmenting the coefficient rows. The
components are identities in degree zero and every positive degree.
Compatible squares and arbitrary coefficient transformations respect
this isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  {P Q : ChainComplex (ChainComplex C ℤ) ℕ}
  {A B : ChainComplex C ℤ}
  {ε : P.X 0 ⟶ A} {δ : Q.X 0 ⟶ B}
  {hε : P.d 1 0 ≫ ε = 0} {hδ : Q.d 1 0 ≫ δ = 0}
  (H : C ⥤ D) [H.Additive]

/-- Coefficients are applied first to integer complexes and then to natural-number rows. -/
abbrev rowCoefficientFunctor :
    ChainComplex (ChainComplex C ℤ) ℕ ⥤ ChainComplex (ChainComplex D ℤ) ℕ :=
  (H.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
    (ComplexShape.down ℕ)

include hε in
/-- The augmentation condition remains a zero composite after applying coefficients. -/
theorem mappedRowAugmentation_boundary :
    ((rowCoefficientFunctor H).obj P).d 1 0 ≫
        (H.mapHomologicalComplex (ComplexShape.down ℤ)).map ε = 0 := by
  change (H.mapHomologicalComplex (ComplexShape.down ℤ)).map (P.d 1 0) ≫
    (H.mapHomologicalComplex (ComplexShape.down ℤ)).map ε = 0
  rw [← Functor.map_comp, hε, Functor.map_zero]

/-- Augmentation commutes with coefficients through identity component isomorphisms. -/
def mapAugmentedRowsIso :
    (rowCoefficientFunctor H).obj (rows P A ε hε) ≅
      rows ((rowCoefficientFunctor H).obj P)
        ((H.mapHomologicalComplex (ComplexShape.down ℤ)).obj A)
        ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map ε)
        (mappedRowAugmentation_boundary (hε := hε) H) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => by cases m <;> exact Iso.refl _)
    (fun i j hij => by
      have hij' : j + 1 = i := hij
      subst i
      let coefficients := H.mapHomologicalComplex (ComplexShape.down ℤ)
      cases j with
      | zero =>
          change 𝟙 (coefficients.obj (P.X 0)) ≫ coefficients.map ε =
            coefficients.map ε ≫ 𝟙 (coefficients.obj A)
          exact (Category.id_comp (coefficients.map ε)).trans
            (Category.comp_id (coefficients.map ε)).symm
      | succ m =>
          change 𝟙 (coefficients.obj (P.X (m + 1))) ≫ coefficients.map (P.d (m + 1) m) =
            coefficients.map (P.d (m + 1) m) ≫ 𝟙 (coefficients.obj (P.X m))
          exact (Category.id_comp (coefficients.map (P.d (m + 1) m))).trans
            (Category.comp_id (coefficients.map (P.d (m + 1) m))).symm)

/-- The coefficient-augmentation isomorphism is the identity on the target row. -/
@[simp]
theorem mapAugmentedRowsIso_hom_f_zero :
    (mapAugmentedRowsIso (hε := hε) H).hom.f 0 =
      𝟙 ((H.mapHomologicalComplex (ComplexShape.down ℤ)).obj A) := rfl

/-- The coefficient-augmentation isomorphism is the identity on each positive row. -/
@[simp]
theorem mapAugmentedRowsIso_hom_f_succ (m : ℕ) :
    (mapAugmentedRowsIso (hε := hε) H).hom.f (m + 1) =
      𝟙 ((H.mapHomologicalComplex (ComplexShape.down ℤ)).obj (P.X m)) := rfl

/-- A compatible augmentation square remains compatible after applying coefficients. -/
theorem mappedRowAugmentation_square (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    ((rowCoefficientFunctor H).map u).f 0 ≫
        (H.mapHomologicalComplex (ComplexShape.down ℤ)).map δ =
      (H.mapHomologicalComplex (ComplexShape.down ℤ)).map ε ≫
        (H.mapHomologicalComplex (ComplexShape.down ℤ)).map v := by
  change (H.mapHomologicalComplex (ComplexShape.down ℤ)).map (u.f 0) ≫
      (H.mapHomologicalComplex (ComplexShape.down ℤ)).map δ =
    (H.mapHomologicalComplex (ComplexShape.down ℤ)).map ε ≫
      (H.mapHomologicalComplex (ComplexShape.down ℤ)).map v
  rw [← Functor.map_comp, w, Functor.map_comp]

/-- Coefficient transport commutes with maps of compatible augmented rows. -/
@[reassoc]
theorem mapAugmentedRowsIso_square (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    (rowCoefficientFunctor H).map (rowsMap (hε := hε) (hδ := hδ) u v w) ≫
        (mapAugmentedRowsIso (hε := hδ) H).hom =
      (mapAugmentedRowsIso (hε := hε) H).hom ≫
        rowsMap
          (hε := mappedRowAugmentation_boundary (hε := hε) H)
          (hδ := mappedRowAugmentation_boundary (hε := hδ) H)
          ((rowCoefficientFunctor H).map u)
          ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map v)
          (mappedRowAugmentation_square H u v w) := by
  let coefficients := H.mapHomologicalComplex (ComplexShape.down ℤ)
  apply HomologicalComplex.hom_ext
  intro m
  cases m with
  | zero =>
      change coefficients.map v ≫ 𝟙 (coefficients.obj B) =
        𝟙 (coefficients.obj A) ≫ coefficients.map v
      exact (Category.comp_id (coefficients.map v)).trans
        (Category.id_comp (coefficients.map v)).symm
  | succ m =>
      change coefficients.map (u.f m) ≫ 𝟙 (coefficients.obj (Q.X m)) =
        𝟙 (coefficients.obj (P.X m)) ≫ coefficients.map (u.f m)
      exact (Category.comp_id (coefficients.map (u.f m))).trans
        (Category.id_comp (coefficients.map (u.f m))).symm

variable {H} {K : C ⥤ D} [K.Additive]

/-- A natural coefficient transformation gives the mapped augmentation square. -/
theorem coefficientRowAugmentation_square (θ : H ⟶ K) :
    (((θ.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
        (ComplexShape.down ℕ)).app P).f 0 ≫
      (K.mapHomologicalComplex (ComplexShape.down ℤ)).map ε =
        (H.mapHomologicalComplex (ComplexShape.down ℤ)).map ε ≫
          (θ.mapHomologicalComplex (ComplexShape.down ℤ)).app A := by
  exact ((θ.mapHomologicalComplex (ComplexShape.down ℤ)).naturality ε).symm

/-- The coefficient-augmentation isomorphism is natural for arbitrary coefficient maps. -/
@[reassoc]
theorem mapAugmentedRowsIso_coefficient_naturality (θ : H ⟶ K) :
    ((θ.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
        (ComplexShape.down ℕ)).app (rows P A ε hε) ≫
      (mapAugmentedRowsIso (hε := hε) K).hom =
        (mapAugmentedRowsIso (hε := hε) H).hom ≫
          rowsMap
            (hε := mappedRowAugmentation_boundary (hε := hε) H)
            (hδ := mappedRowAugmentation_boundary (hε := hε) K)
            (((θ.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
              (ComplexShape.down ℕ)).app P)
            ((θ.mapHomologicalComplex (ComplexShape.down ℤ)).app A)
            (coefficientRowAugmentation_square (ε := ε) θ) := by
  let sourceCoefficients := H.mapHomologicalComplex (ComplexShape.down ℤ)
  let targetCoefficients := K.mapHomologicalComplex (ComplexShape.down ℤ)
  let coefficientMap : sourceCoefficients ⟶ targetCoefficients :=
    θ.mapHomologicalComplex (ComplexShape.down ℤ)
  apply HomologicalComplex.hom_ext
  intro m
  cases m with
  | zero =>
      change coefficientMap.app A ≫ 𝟙 (targetCoefficients.obj A) =
        𝟙 (sourceCoefficients.obj A) ≫ coefficientMap.app A
      exact (Category.comp_id (coefficientMap.app A)).trans
        (Category.id_comp (coefficientMap.app A)).symm
  | succ m =>
      change coefficientMap.app (P.X m) ≫ 𝟙 (targetCoefficients.obj (P.X m)) =
        𝟙 (sourceCoefficients.obj (P.X m)) ≫ coefficientMap.app (P.X m)
      exact (Category.comp_id (coefficientMap.app (P.X m))).trans
        (Category.id_comp (coefficientMap.app (P.X m))).symm

end HomologicalComplex₂.NatRowAugmentation
