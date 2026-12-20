/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Multiples of coefficient transformations and right derivation

Natural-number multiples of coefficient transformations commute with passage
to the homotopy category and with the canonical transformation between right
derived functors. The latter identity follows from the derived-unit factorization.
-/

@[expose] public noncomputable section

namespace CategoryTheory

section Homotopy

universe uV uW vV vW uι

variable {V : Type uV} {W : Type uW} [Category.{vV} V] [Category.{vW} W]
  [Preadditive V] [Preadditive W] {F G : V ⥤ W} [F.Additive] [G.Additive]
  {ι : Type uι}

/-- Multiples of coefficient transformations retain their scalar action on homotopy classes. -/
theorem NatTrans.mapHomotopyCategory_nsmul (τ : F ⟶ G) (c : ComplexShape ι) (n : ℕ) :
    (n • τ).mapHomotopyCategory c = n • τ.mapHomotopyCategory c := by
  ext A
  change (HomotopyCategory.quotient W c).map
      (((n • τ).mapHomologicalComplex c).app A.as) =
    n • (HomotopyCategory.quotient W c).map ((τ.mapHomologicalComplex c).app A.as)
  have h : ((n • τ).mapHomologicalComplex c).app A.as =
      n • (τ.mapHomologicalComplex c).app A.as := by
    ext i
    rfl
  rw [h, Functor.map_nsmul]

end Homotopy

namespace Functor

universe uC uD uH vC vD vH

variable {C : Type uC} {D : Type uD} {H : Type uH}
  [Category.{vC} C] [Category.{vD} D] [Category.{vH} H] [Preadditive H]
  {F F' : C ⥤ H} {L : C ⥤ D} (RF RF' : D ⥤ H)
  (α : F ⟶ L ⋙ RF) (α' : F' ⟶ L ⋙ RF') (W : MorphismProperty C)
  [L.IsLocalization W] [RF.IsRightDerivedFunctor α W]

/-- The canonical right-derived transformation commutes with natural-number multiples. -/
theorem rightDerivedNatTrans_nsmul (τ : F ⟶ F') (n : ℕ) :
    rightDerivedNatTrans RF RF' α α' W (n • τ) =
      n • rightDerivedNatTrans RF RF' α α' W τ := by
  apply RF.rightDerived_ext α W RF'
  ext X
  change α.app X ≫ (rightDerivedNatTrans RF RF' α α' W (n • τ)).app (L.obj X) =
    α.app X ≫ (n • (rightDerivedNatTrans RF RF' α α' W τ).app (L.obj X))
  rw [Preadditive.comp_nsmul,
    rightDerivedNatTrans_app RF RF' α α' W (n • τ) X,
    rightDerivedNatTrans_app RF RF' α α' W τ X]
  change (n • τ.app X) ≫ α'.app X = n • (τ.app X ≫ α'.app X)
  exact Preadditive.nsmul_comp (τ.app X) (α'.app X) n

end Functor

end CategoryTheory
