/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FourTermCoefficientColimitBoundary
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Cofinal index transport of coefficient boundaries

A change of index gives the native colimit-precomposition map of coefficient functors.
Finality makes this map a natural isomorphism. Its original component squares identify
the two transported boundaries as arrows through native kernel and cokernel isomorphisms;
no invertibility of either boundary map is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vK uK vJ uJ vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {K : Type uK} [Category.{vK} K] {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasColimitsOfShape K D] [HasColimitsOfShape J D]
  (H : J ⥤ (C ⥤ D)) [∀ j : J, (H.obj j).Additive] (R : K ⥤ J)

local notation "A" => (R ⋙ H).flip ⋙ colim (J := K) (C := D)
local notation "B" => H.flip ⋙ colim (J := J) (C := D)

/-- Native colimit precomposition gives the whole coefficient natural transformation. -/
def coefficientIndexColimitMap : A ⟶ B where
  app X := colimit.pre (H.flip.obj X) R
  naturality {X Y} f := by
    change (colim (J := K) (C := D)).map (whiskerLeft R (H.flip.map f)) ≫
        colimit.pre (H.flip.obj Y) R =
      colimit.pre (H.flip.obj X) R ≫ (colim (J := J) (C := D)).map (H.flip.map f)
    exact (colimit.pre_map (H.flip.map f) R).symm

/-- The native coefficient-index map retains every original cocone injection. -/
@[reassoc]
theorem coefficientIndexColimitMap_ι (X : C) (k : K) :
    colimit.ι ((R ⋙ H).flip.obj X) k ≫ (coefficientIndexColimitMap H R).app X =
      colimit.ι (H.flip.obj X) (R.obj k) := by
  exact colimit.ι_pre (H.flip.obj X) R k

variable [R.Final]

/-- Finality gives the natural isomorphism of the actual coefficient colimits. -/
def cofinalCoefficientColimitIso : A ≅ B :=
  NatIso.ofComponents (fun X => asIso (colimit.pre (H.flip.obj X) R))
    (fun f => (coefficientIndexColimitMap H R).naturality f)

variable {S : ComposableArrows C 3} (hS : S.Exact)

/-- The original maps of the cofinal coefficient isomorphism identify the two boundary arrows. -/
def cofinalCoefficientBoundaryArrowIso :
    Arrow.mk (hS.fourTermBoundaryTransport A) ≅ Arrow.mk (hS.fourTermBoundaryTransport B) := by
  let e := cofinalCoefficientColimitIso H R
  let e₀ := e.app (S.obj' 0)
  let e₁ := e.app (S.obj' 1)
  let e₂ := e.app (S.obj' 2)
  let e₃ := e.app (S.obj' 3)
  let c := cokernel.mapIso (A.map (S.map' 0 1)) (B.map (S.map' 0 1)) e₀ e₁
    (e.hom.naturality (S.map' 0 1))
  let k := kernel.mapIso (A.map (S.map' 2 3)) (B.map (S.map' 2 3)) e₂ e₃
    (e.hom.naturality (S.map' 2 3))
  exact Arrow.isoMk c k (hS.fourTermBoundaryTransport_coefficient_naturality A B e.hom)

end CategoryTheory.ComposableArrows.Exact
