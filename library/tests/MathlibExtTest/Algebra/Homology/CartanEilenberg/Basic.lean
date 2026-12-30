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

public import MathlibExt.Algebra.Homology.CartanEilenberg.Basic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {L : ChainComplex C ℕ}

example (P : CartanEilenbergResolution L) :
    ProjectiveResolution (L.boundaryFrom 0) :=
  P.boundaryResolution 0

example (P : CartanEilenbergResolution L) :
    ProjectiveResolution (L.homology 1) :=
  P.homologyResolution 1

example (P : CartanEilenbergResolution L) :
    ProjectiveResolution.HorseshoeData
      (L.boundaryCyclesHomologyShortExact 0)
      (P.boundaryResolution 1) (P.homologyResolution 0) :=
  P.cyclesHorseshoe 0

example (P : CartanEilenbergResolution L) :
    (P.cyclesHorseshoe 1).Spec :=
  P.cyclesSpec 1

example (P : CartanEilenbergResolution L) :
    ProjectiveResolution.HorseshoeData
      (L.cyclesTermBoundaryShortExact 0)
      (P.cyclesHorseshoe 0).middle (P.boundaryResolution 0) :=
  P.termHorseshoe 0

example (P : CartanEilenbergResolution L) :
    (P.termHorseshoe 1).Spec :=
  P.termSpec 1

example (P : CartanEilenbergResolution L) :
    ProjectiveResolution (L.cycles 0) :=
  P.cyclesResolution 0

example (P : CartanEilenbergResolution L) :
    ProjectiveResolution (L.X 1) :=
  P.termResolution 1

example (P : CartanEilenbergResolution L) :
    (P.cyclesShortComplex 0).ShortExact :=
  P.cyclesShortExact 0

example (P : CartanEilenbergResolution L) :
    (P.termShortComplex 1).ShortExact :=
  P.termShortExact 1

example
    (PB : ∀ j : ℕ, ProjectiveResolution (L.boundaryFrom j))
    (PH : ∀ j : ℕ, ProjectiveResolution (L.homology j)) :
    CartanEilenbergResolution L :=
  CartanEilenbergResolution.ofResolutions L PB PH

example
    (PB : ∀ j : ℕ, ProjectiveResolution (L.boundaryFrom j))
    (PH : ∀ j : ℕ, ProjectiveResolution (L.homology j)) :
    (CartanEilenbergResolution.ofResolutions L PB PH).boundaryResolution 0 =
      PB 0 :=
  by simp

example
    (PB : ∀ j : ℕ, ProjectiveResolution (L.boundaryFrom j))
    (PH : ∀ j : ℕ, ProjectiveResolution (L.homology j)) :
    (CartanEilenbergResolution.ofResolutions L PB PH).homologyResolution 1 =
      PH 1 :=
  by simp

end HomologicalComplex

end
