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

public import MathlibExt.Algebra.Homology.CartanEilenberg.RowHomologyPositive

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.CartanEilenbergResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {L : ChainComplex C ℕ} (P : CartanEilenbergResolution L)

example (a q : ℕ) :
    (P.bicomplex.X a).homology (q + 1) ≅
      (P.homologyResolution (q + 1)).complex.X a :=
  P.cartanEilenbergRowHomologySuccIso a q

example (a q : ℕ) :
    (P.bicomplex.X a).homologyπ (q + 1) ≫
        (P.cartanEilenbergRowHomologySuccIso a q).hom =
      (P.cartanEilenbergRowCyclesSuccIso a q).hom ≫
        (P.cyclesHorseshoe (q + 1)).p.f a :=
  P.homologyπ_comp_cartanEilenbergRowHomologySuccIso_hom a q

example (a q : ℕ) :
    HomologicalComplex.homologyMap (P.bicomplex.d (a + 1) a) (q + 1) ≫
        (P.cartanEilenbergRowHomologySuccIso a q).hom =
      (P.cartanEilenbergRowHomologySuccIso (a + 1) q).hom ≫
        (P.homologyResolution (q + 1)).complex.d (a + 1) a :=
  P.cartanEilenbergRowHomologySuccIso_naturality a q

example (q : ℕ) :
    P.bicomplex.verticalHomologyComplex (q + 1) ≅
      (P.homologyResolution (q + 1)).complex :=
  P.cartanEilenbergVerticalHomologySuccComplexIso q

example (a q : ℕ) :
    (P.cartanEilenbergVerticalHomologySuccComplexIso q).hom.f a =
      (P.cartanEilenbergRowHomologySuccIso a q).hom := by
  simp

example (a q : ℕ) :
    (P.cartanEilenbergVerticalHomologySuccComplexIso q).inv.f a =
      (P.cartanEilenbergRowHomologySuccIso a q).inv := by
  simp

example (q : ℕ) : ProjectiveResolution (L.homology (q + 1)) :=
  P.cartanEilenbergVerticalHomologySuccResolution q

example (q : ℕ) :
    (P.cartanEilenbergVerticalHomologySuccResolution q).complex =
      P.bicomplex.verticalHomologyComplex (q + 1) := by
  exact P.cartanEilenbergVerticalHomologySuccResolution_complex q

example (q : ℕ) :
    (P.cartanEilenbergVerticalHomologySuccResolution q).π =
      (P.cartanEilenbergVerticalHomologySuccComplexIso q).hom ≫
        (P.homologyResolution (q + 1)).π := by
  exact P.cartanEilenbergVerticalHomologySuccResolution_π q

example (q a : ℕ) : Projective
    ((P.cartanEilenbergVerticalHomologySuccResolution q).complex.X a) := by
  infer_instance

example (q : ℕ) : QuasiIso
    (P.cartanEilenbergVerticalHomologySuccResolution q).π := by
  infer_instance

example :
    (P.bicomplex.X 0).homology 1 ≅
      (P.homologyResolution 1).complex.X 0 := by
  simpa using P.cartanEilenbergRowHomologySuccIso 0 0

example :
    (P.bicomplex.X 1).homology 1 ≅
      (P.homologyResolution 1).complex.X 1 := by
  simpa using P.cartanEilenbergRowHomologySuccIso 1 0

end HomologicalComplex.CartanEilenbergResolution

end
