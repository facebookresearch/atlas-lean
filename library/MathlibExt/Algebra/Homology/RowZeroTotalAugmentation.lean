/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Actual augmentation through the native row-zero bicomplex

A map from the original resolution-degree-zero row that kills the
incoming vertical differential defines a native bicomplex map to
the single row. Native totalization gives its chain-map law. The
original summand readers retain the given augmentation in degree
zero and kill every other resolution degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) (A : ChainComplex C ℤ)
    (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)

local notation "S" => ((HomologicalComplex.single (ChainComplex C ℤ) (.down ℤ) 0).obj A).flip

include w in
private theorem rowZeroAugmentation_condition :
    ∀ i : ℤ, (ComplexShape.down ℤ).Rel i 0 → M.flip.d i 0 ≫ α = 0 := by
  intro i hi
  change 1 = i at hi
  subst i
  exact w

/-- The actual row-zero map and its vertical compatibility define the native bicomplex map. -/
def rowZeroAugmentation : M ⟶ S :=
  (HomologicalComplex₂.flipFunctor C (.down ℤ) (.down ℤ)).map
    (HomologicalComplex.mkHomToSingle α (by exact rowZeroAugmentation_condition M A α w))

/-- The native single-row coordinate retains the given original row map. -/
@[reassoc]
theorem rowZeroAugmentation_rowZero :
    ((HomologicalComplex₂.flipFunctor C (.down ℤ) (.down ℤ)).map
        (rowZeroAugmentation M A α w)).f 0 ≫
      (HomologicalComplex.singleObjXSelf (.down ℤ) 0 A).hom = α := by
  change (HomologicalComplex.mkHomToSingle α
    (by exact rowZeroAugmentation_condition M A α w)).f 0 ≫
      (HomologicalComplex.singleObjXSelf (.down ℤ) 0 A).hom = α
  rw [HomologicalComplex.mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Nonzero resolution-degree components have the native zero single-row target. -/
theorem rowZeroAugmentation_f_ne_zero (p q : ℤ) (hq : q ≠ 0) :
    ((rowZeroAugmentation M A α w).f p).f q = 0 := by
  have hS : IsZero
      (((HomologicalComplex.single (ChainComplex C ℤ) (.down ℤ) 0).obj A).X q) :=
    HomologicalComplex.isZero_single_obj_X (.down ℤ) 0 A q hq
  have hz : IsZero ((S.X p).X q) := (eval C (.down ℤ) p).map_isZero hS
  exact hz.eq_of_tgt _ _

variable [TotalComplexShape (.down ℤ) (.down ℤ) (.down ℤ)]
    [M.HasTotal (.down ℤ)] [S.HasTotal (.down ℤ)]

/-- Native totalization assembles the actual map to the single-row total. -/
def rowZeroTotalAugmentation : M.total (.down ℤ) ⟶ S.total (.down ℤ) :=
  HomologicalComplex₂.total.map (rowZeroAugmentation M A α w) (.down ℤ)

/-- The original total summand maps through the same native row-zero component. -/
@[reassoc]
theorem ι_rowZeroTotalAugmentation (p q n : ℤ)
    (h : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (p, q) = n) :
    M.ιTotal (.down ℤ) p q n h ≫ (rowZeroTotalAugmentation M A α w).f n =
      ((rowZeroAugmentation M A α w).f p).f q ≫ S.ιTotal (.down ℤ) p q n h :=
  HomologicalComplex₂.total.ιTotal_map (rowZeroAugmentation M A α w) (.down ℤ) p q n h

/-- Every nonzero resolution-degree summand is killed by the actual total augmentation. -/
@[reassoc]
theorem ι_rowZeroTotalAugmentation_ne_zero (p q n : ℤ) (hq : q ≠ 0)
    (h : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (p, q) = n) :
    M.ιTotal (.down ℤ) p q n h ≫ (rowZeroTotalAugmentation M A α w).f n = 0 := by
  rw [ι_rowZeroTotalAugmentation, rowZeroAugmentation_f_ne_zero M A α w p q hq, zero_comp]

end HomologicalComplex₂
