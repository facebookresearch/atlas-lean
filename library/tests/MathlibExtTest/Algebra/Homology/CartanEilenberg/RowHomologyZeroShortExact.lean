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


public import MathlibExt.Algebra.Homology.CartanEilenberg.RowHomologyZeroShortExact

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.CartanEilenbergResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {L : ChainComplex C ℕ} (P : CartanEilenbergResolution L)

example :
    (P.homologyResolution 0).complex ⟶
      P.bicomplex.verticalHomologyComplex 0 :=
  P.cartanEilenbergVerticalHomologyZeroι

example :
    P.bicomplex.verticalHomologyComplex 0 ⟶
      (P.boundaryResolution 0).complex :=
  P.cartanEilenbergVerticalHomologyZeroπ

example (a : ℕ) :
    (P.cartanEilenbergVerticalHomologyZeroι).f a =
      biprod.inl ≫ (P.rowHomologyZeroIso a).inv :=
  P.cartanEilenbergVerticalHomologyZeroι_f a

example :
    (P.cartanEilenbergVerticalHomologyZeroι).f 0 =
      biprod.inl ≫ (P.rowHomologyZeroIso 0).inv :=
  P.cartanEilenbergVerticalHomologyZeroι_f 0

example (a : ℕ) :
    (P.cartanEilenbergVerticalHomologyZeroι).f a ≫
        (P.rowHomologyZeroIso a).hom =
      biprod.inl :=
  P.cartanEilenbergVerticalHomologyZeroι_f_comp_rowHomologyZeroIso_hom a

example (a : ℕ) :
    (P.cartanEilenbergVerticalHomologyZeroπ).f a =
      (P.rowHomologyZeroIso a).hom ≫ biprod.snd :=
  P.cartanEilenbergVerticalHomologyZeroπ_f a

example :
    (P.cartanEilenbergVerticalHomologyZeroπ).f 0 =
      (P.rowHomologyZeroIso 0).hom ≫ biprod.snd :=
  P.cartanEilenbergVerticalHomologyZeroπ_f 0

example (a : ℕ) :
    (P.rowHomologyZeroIso a).inv ≫
        (P.cartanEilenbergVerticalHomologyZeroπ).f a =
      biprod.snd :=
  P.rowHomologyZeroIso_inv_comp_cartanEilenbergVerticalHomologyZeroπ_f a

example :
    P.cartanEilenbergVerticalHomologyZeroι ≫
        P.cartanEilenbergVerticalHomologyZeroπ = 0 :=
  P.cartanEilenbergVerticalHomologyZeroι_comp_π

example : ShortComplex (ChainComplex C ℕ) :=
  P.cartanEilenbergVerticalHomologyZeroShortComplex

example :
    (P.cartanEilenbergVerticalHomologyZeroShortComplex).X₁ =
      (P.homologyResolution 0).complex :=
  P.cartanEilenbergVerticalHomologyZeroShortComplex_X₁

example :
    (P.cartanEilenbergVerticalHomologyZeroShortComplex).X₂ =
      P.bicomplex.verticalHomologyComplex 0 :=
  P.cartanEilenbergVerticalHomologyZeroShortComplex_X₂

example :
    (P.cartanEilenbergVerticalHomologyZeroShortComplex).X₃ =
      (P.boundaryResolution 0).complex :=
  P.cartanEilenbergVerticalHomologyZeroShortComplex_X₃

example :
    (P.cartanEilenbergVerticalHomologyZeroShortComplex).f =
      P.cartanEilenbergVerticalHomologyZeroι :=
  P.cartanEilenbergVerticalHomologyZeroShortComplex_f

example :
    (P.cartanEilenbergVerticalHomologyZeroShortComplex).g =
      P.cartanEilenbergVerticalHomologyZeroπ :=
  P.cartanEilenbergVerticalHomologyZeroShortComplex_g

example :
    (P.cartanEilenbergVerticalHomologyZeroShortComplex).ShortExact :=
  P.cartanEilenbergVerticalHomologyZeroShortExact

example : Mono P.cartanEilenbergVerticalHomologyZeroι := by
  let h := P.cartanEilenbergVerticalHomologyZeroShortExact
  exact h.mono_f

example : Epi P.cartanEilenbergVerticalHomologyZeroπ := by
  let h := P.cartanEilenbergVerticalHomologyZeroShortExact
  exact h.epi_g

example :
    (P.homologyResolution 0).complex.X 0 ⟶
      (P.bicomplex.verticalHomologyComplex 0).X 0 :=
  (P.cartanEilenbergVerticalHomologyZeroι).f 0

example :
    (P.bicomplex.verticalHomologyComplex 0).X 0 ⟶
      (P.boundaryResolution 0).complex.X 0 :=
  (P.cartanEilenbergVerticalHomologyZeroπ).f 0

example :
    (P.boundaryResolution 0).complex.X 1 ⟶
      (P.homologyResolution 0).complex.X 0 :=
  P.rowHomologyZeroCross 0

end HomologicalComplex.CartanEilenbergResolution

end
