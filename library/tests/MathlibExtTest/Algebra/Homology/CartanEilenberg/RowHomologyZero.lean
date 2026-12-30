/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module


public import MathlibExt.Algebra.Homology.CartanEilenberg.RowHomologyZero

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.CartanEilenbergResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {L : ChainComplex C ℕ} (P : CartanEilenbergResolution L)

example (a : ℕ) :
    (P.termResolution 0).complex.X a ⟶
      (P.homologyResolution 0).complex.X a ⊞
        (P.boundaryResolution 0).complex.X a :=
  P.rowHomologyZeroProjection a

example (a : ℕ) :
    (P.rowHomologyZeroCompositeCofork a).π =
      biprod.lift
        ((P.termComponentSplitting a 0).r ≫
          (P.cyclesComponentShortComplex a 0).g)
        (P.termComponentShortComplex a 0).g := by
  change P.rowHomologyZeroProjection a = _
  exact P.rowHomologyZeroProjection_eq a

example (a : ℕ) :
    (P.termComponentShortComplex a 0).f ≫
        P.rowHomologyZeroProjection a =
      (P.cyclesComponentShortComplex a 0).g ≫ biprod.inl :=
  P.termComponent_f_comp_rowHomologyZeroProjection a

example :
    (P.termComponentShortComplex 0 0).f ≫
        P.rowHomologyZeroProjection 0 =
      (P.cyclesComponentShortComplex 0 0).g ≫ biprod.inl :=
  P.termComponent_f_comp_rowHomologyZeroProjection 0

example (a : ℕ) :
    IsColimit (P.rowHomologyZeroCompositeCofork a) :=
  P.rowHomologyZeroCompositeCoforkIsColimit a

example (a : ℕ) : IsColimit (P.rowHomologyZeroCofork a) :=
  P.rowHomologyZeroCoforkIsColimit a

example (a : ℕ) :
    (P.rowHomologyZeroCofork a).π =
      P.rowHomologyZeroProjection a :=
  P.rowHomologyZeroCofork_π a

example (a : ℕ) :
    ((P.bicomplex.X a).sc' 1 0 0).RightHomologyData :=
  P.rowHomologyZeroRightData a

example (a : ℕ) :
    (P.bicomplex.X a).homology 0 ≅
      (P.homologyResolution 0).complex.X a ⊞
        (P.boundaryResolution 0).complex.X a :=
  P.rowHomologyZeroIso a

example :
    (P.bicomplex.X 0).homology 0 ≅
      (P.homologyResolution 0).complex.X 0 ⊞
        (P.boundaryResolution 0).complex.X 0 :=
  P.rowHomologyZeroIso 0

example :
    (P.bicomplex.X 1).homology 0 ≅
      (P.homologyResolution 0).complex.X 1 ⊞
        (P.boundaryResolution 0).complex.X 1 :=
  P.rowHomologyZeroIso 1

example (a : ℕ) :
    (P.bicomplex.X a).pOpcycles 0 ≫
        ((P.bicomplex.X a).opcyclesIsoSc' 1 0 0 (by simp) (by simp)).hom ≫
        (P.rowHomologyZeroRightData a).opcyclesIso.hom =
      P.rowHomologyZeroProjection a :=
  P.rowHomologyZero_pOpcycles_comp_explicitQuotient a

end HomologicalComplex.CartanEilenbergResolution

end
