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

public import MathlibExt.Algebra.Homology.CartanEilenberg.RowHomologyZeroDifferential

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
    ((P.homologyResolution 0).complex.X (a + 1) ⊞
        (P.boundaryResolution 0).complex.X (a + 1)) ⟶
      ((P.homologyResolution 0).complex.X a ⊞
        (P.boundaryResolution 0).complex.X a) :=
  P.rowHomologyZeroCoordinateMap a

example :
    ((P.homologyResolution 0).complex.X 1 ⊞
        (P.boundaryResolution 0).complex.X 1) ⟶
      ((P.homologyResolution 0).complex.X 0 ⊞
        (P.boundaryResolution 0).complex.X 0) :=
  P.rowHomologyZeroCoordinateMap 0

example (a : ℕ) :
    P.rowHomologyZeroProjection (a + 1) ≫
        P.rowHomologyZeroCoordinateMap a =
      (P.termResolution 0).complex.d (a + 1) a ≫
        P.rowHomologyZeroProjection a :=
  P.rowHomologyZeroProjection_comp_coordinateMap a

example (a : ℕ) :
    biprod.inl ≫ P.rowHomologyZeroCoordinateMap a =
      (P.homologyResolution 0).complex.d (a + 1) a ≫ biprod.inl :=
  P.biprod_inl_comp_rowHomologyZeroCoordinateMap a

example (a : ℕ) :
    P.rowHomologyZeroCoordinateMap a ≫ biprod.snd =
      biprod.snd ≫
        (P.boundaryResolution 0).complex.d (a + 1) a :=
  P.rowHomologyZeroCoordinateMap_comp_biprod_snd a

example (a : ℕ) :
    (P.boundaryResolution 0).complex.X (a + 1) ⟶
      (P.homologyResolution 0).complex.X a :=
  P.rowHomologyZeroCross a

example :
    (P.boundaryResolution 0).complex.X 1 ⟶
      (P.homologyResolution 0).complex.X 0 :=
  P.rowHomologyZeroCross 0

example (a : ℕ) :
    P.rowHomologyZeroCoordinateMap a =
      Biprod.ofComponents
        ((P.homologyResolution 0).complex.d (a + 1) a) 0
        (P.rowHomologyZeroCross a)
        ((P.boundaryResolution 0).complex.d (a + 1) a) :=
  P.rowHomologyZeroCoordinateMap_eq a

example (a : ℕ) :
    HomologicalComplex.homologyMap (P.bicomplex.d (a + 1) a) 0 ≫
        (P.rowHomologyZeroIso a).hom =
      (P.rowHomologyZeroIso (a + 1)).hom ≫
        P.rowHomologyZeroCoordinateMap a :=
  P.rowHomologyZeroIso_naturality a

example (a : ℕ) :
    (P.rowHomologyZeroIso (a + 1)).inv ≫
        HomologicalComplex.homologyMap (P.bicomplex.d (a + 1) a) 0 ≫
        (P.rowHomologyZeroIso a).hom =
      P.rowHomologyZeroCoordinateMap a :=
  P.rowHomologyZeroIso_conjugation a

example (a : ℕ) :
    (P.rowHomologyZeroIso (a + 1)).inv ≫
        (P.bicomplex.verticalHomologyComplex 0).d (a + 1) a ≫
        (P.rowHomologyZeroIso a).hom =
      Biprod.ofComponents
        ((P.homologyResolution 0).complex.d (a + 1) a) 0
        (P.rowHomologyZeroCross a)
        ((P.boundaryResolution 0).complex.d (a + 1) a) :=
  P.rowHomologyZeroIso_d a

end HomologicalComplex.CartanEilenbergResolution

end
