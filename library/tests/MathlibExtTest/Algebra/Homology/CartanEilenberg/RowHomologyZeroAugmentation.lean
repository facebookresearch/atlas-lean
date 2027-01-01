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


public import MathlibExt.Algebra.Homology.CartanEilenberg.RowHomologyZeroAugmentation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace HomologicalComplex.CartanEilenbergResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {L : ChainComplex C ℕ} (P : CartanEilenbergResolution L)

example (a : ℕ) : (P.boundaryResolution 0).complex.ExactAt a :=
  P.boundaryResolutionZero_acyclic a

example : (P.boundaryResolution 0).complex.ExactAt 0 :=
  P.boundaryResolutionZero_acyclic 0

example : QuasiIso P.cartanEilenbergVerticalHomologyZeroι :=
  P.cartanEilenbergVerticalHomologyZeroι_quasiIso

example :
    P.cartanEilenbergVerticalHomologyZeroι ≫
        P.rowHomologyAugmentation 0 =
      (P.homologyResolution 0).π :=
  P.cartanEilenbergVerticalHomologyZeroι_comp_rowHomologyAugmentation

example :
    (P.cartanEilenbergVerticalHomologyZeroι).f 0 ≫
        (P.rowHomologyAugmentation 0).f 0 =
      (P.homologyResolution 0).π.f 0 := by
  have h := HomologicalComplex.congr_hom
    P.cartanEilenbergVerticalHomologyZeroι_comp_rowHomologyAugmentation 0
  simpa only [HomologicalComplex.comp_f] using h

example :
    (P.rowHomologyAugmentation 0).f 0 =
      P.termColumnZeroHomologyAugmentation 0 :=
  P.rowHomologyAugmentation_f_zero 0

example (n : ℕ) :
    (P.rowHomologyAugmentation 0).f (n + 1) = 0 :=
  P.rowHomologyAugmentation_f_succ 0 n

example : QuasiIso (P.rowHomologyAugmentation 0) :=
  P.rowHomologyZeroAugmentation_quasiIso

example :
    (P.boundaryResolution 0).complex.X 1 ⟶
      (P.homologyResolution 0).complex.X 0 :=
  P.rowHomologyZeroCross 0

example : L.boundaryFrom 0 ≅ 0 :=
  L.boundaryFromZeroIso

end HomologicalComplex.CartanEilenbergResolution

end
