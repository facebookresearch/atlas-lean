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

public import MathlibExt.Algebra.Homology.CartanEilenberg.ColumnZeroAugmentation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {L : ChainComplex C ℕ} (P : CartanEilenbergResolution L)

namespace CartanEilenbergResolution

example : P.bicomplex.X 0 ⟶ L :=
  P.termColumnZeroAugmentation

example (j : ℕ) :
    P.termColumnZeroAugmentation.f j =
      (P.termResolution j).π.f 0 :=
  P.termColumnZeroAugmentation_f j

example :
    P.bicomplex.d 1 0 ≫ P.termColumnZeroAugmentation = 0 :=
  P.bicomplex_d_one_zero_comp_termColumnZeroAugmentation

example (q : ℕ) :
    (P.bicomplex.verticalHomologyComplex q).X 0 ⟶ L.homology q :=
  P.termColumnZeroHomologyAugmentation q

example (q : ℕ) :
    P.termColumnZeroHomologyAugmentation q =
      HomologicalComplex.homologyMap P.termColumnZeroAugmentation q :=
  P.termColumnZeroHomologyAugmentation_eq_homologyMap q

example (q : ℕ) :
    (P.bicomplex.verticalHomologyComplex q).d 1 0 ≫
        P.termColumnZeroHomologyAugmentation q = 0 :=
  P.verticalHomologyComplex_d_one_zero_comp_termColumnZeroHomologyAugmentation q

example (q : ℕ) :
    P.bicomplex.verticalHomologyComplex q ⟶
      (ChainComplex.single₀ C).obj (L.homology q) :=
  P.rowHomologyAugmentation q

example (q : ℕ) :
    (P.rowHomologyAugmentation q).f 0 =
      P.termColumnZeroHomologyAugmentation q :=
  P.rowHomologyAugmentation_f_zero q

example (q n : ℕ) :
    (P.rowHomologyAugmentation q).f (n + 1) = 0 :=
  P.rowHomologyAugmentation_f_succ q n

example :
    (P.rowHomologyAugmentation 0).f 0 =
      P.termColumnZeroHomologyAugmentation 0 :=
  P.rowHomologyAugmentation_f_zero 0

end CartanEilenbergResolution

end HomologicalComplex

end
