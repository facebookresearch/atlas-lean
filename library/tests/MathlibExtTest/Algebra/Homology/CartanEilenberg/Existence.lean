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

public import MathlibExt.Algebra.Homology.CartanEilenberg.Existence

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasProjectiveResolutions C]
variable (L : ChainComplex C ℕ)

example : CartanEilenbergResolution L :=
  CartanEilenbergResolution.of L

example (j : ℕ) :
    (CartanEilenbergResolution.of L).boundaryResolution j =
      CategoryTheory.projectiveResolution (L.boundaryFrom j) := by
  simp

example (j : ℕ) :
    (CartanEilenbergResolution.of L).homologyResolution j =
      CategoryTheory.projectiveResolution (L.homology j) := by
  simp

example :
    ProjectiveResolution.HorseshoeData
      (L.boundaryCyclesHomologyShortExact 0)
      ((CartanEilenbergResolution.of L).boundaryResolution 1)
      ((CartanEilenbergResolution.of L).homologyResolution 0) :=
  (CartanEilenbergResolution.of L).cyclesHorseshoe 0

example :
    ProjectiveResolution.HorseshoeData
      (L.cyclesTermBoundaryShortExact 1)
      ((CartanEilenbergResolution.of L).cyclesHorseshoe 1).middle
      ((CartanEilenbergResolution.of L).boundaryResolution 1) :=
  (CartanEilenbergResolution.of L).termHorseshoe 1

example :
    ((CartanEilenbergResolution.of L).cyclesHorseshoe 0).Spec :=
  (CartanEilenbergResolution.of L).cyclesSpec 0

example :
    ((CartanEilenbergResolution.of L).termHorseshoe 1).Spec :=
  (CartanEilenbergResolution.of L).termSpec 1

example :
    ((CartanEilenbergResolution.of L).cyclesResolution 0).complex.X 1 ≅
      ((CartanEilenbergResolution.of L).boundaryResolution 1).complex.X 1 ⊞
        ((CartanEilenbergResolution.of L).homologyResolution 0).complex.X 1 :=
  ((CartanEilenbergResolution.of L).cyclesSpec 0).middleXIso 1

example :
    ((CartanEilenbergResolution.of L).cyclesShortComplex 0).ShortExact :=
  (CartanEilenbergResolution.of L).cyclesShortExact 0

example :
    ((CartanEilenbergResolution.of L).termShortComplex 1).ShortExact :=
  (CartanEilenbergResolution.of L).termShortExact 1

example (j a : ℕ) :
    Projective
      (((CartanEilenbergResolution.of L).cyclesResolution j).complex.X a) := by
  infer_instance

example (j a : ℕ) :
    Projective
      (((CartanEilenbergResolution.of L).termResolution j).complex.X a) := by
  infer_instance

example (j : ℕ) :
    QuasiIso ((CartanEilenbergResolution.of L).cyclesResolution j).π := by
  infer_instance

example (j : ℕ) :
    QuasiIso ((CartanEilenbergResolution.of L).termResolution j).π := by
  infer_instance

example : Nonempty (CartanEilenbergResolution L) :=
  CartanEilenbergResolution.nonempty L

example : CartanEilenbergResolution (0 : ChainComplex C ℕ) :=
  CartanEilenbergResolution.of 0

example (X : C) :
    CartanEilenbergResolution ((ChainComplex.single₀ C).obj X) :=
  CartanEilenbergResolution.of _

example :
    ProjectiveResolution (L.boundaryFrom 0) :=
  (CartanEilenbergResolution.of L).boundaryResolution 0

example : L.boundaryFrom 0 ≅ 0 :=
  L.boundaryFromZeroIso

end HomologicalComplex

end
