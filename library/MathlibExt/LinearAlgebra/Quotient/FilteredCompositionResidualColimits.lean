/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionResidualCocones
public import MathlibExt.CategoryTheory.Limits.CokernelDiagramColimits
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Colimit readouts of filtered-composition residuals

For any diagram selecting filtration levels, the cokernel of the comparison
on colimit objects is the colimit of the original residual quotients. The
existing chosen-cokernel/residual isomorphism gives the corresponding chart
on the chosen-cokernel diagram. Compatible maps and cocones give universal
tests for vanishing; no pointwise-vanishing premise is used to construct the
colimit chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM uN uP uI vJ uJ

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  {I : Type uI} [Preorder I]
  (F : I → Submodule R M) (G : I → Submodule R N) (H : I → Submodule R P)
  (mF : Monotone F) (mG : Monotone G) (mH : Monotone H)
  (hsource : ∀ i, F i ≤ (G i).comap f) (hcomp : ∀ i, G i ≤ (H i).comap g)
  {J : Type uJ} [Category.{vJ} J] (r : J ⥤ I)
  [HasColimitsOfShape J (ModuleCat.{uM} R)]

local notation "rc" =>
  f.compositionResidualCoforkAlong g F G H mF mG mH hcomp r
local notation "rh" =>
  f.compositionResidualCoforkAlong_pointwiseIsColimit g F G H mF mG mH hsource hcomp r

/-- The colimit of residuals is the chosen cokernel of the comparison on colimit objects. -/
def compositionResidualColimitIso :
    cokernel (colim.map (Functor.whiskerLeft r
      (f.compositionObstructionTransformation g F G H mF mG mH hcomp))) ≅
      colimit (r ⋙ f.compositionResidualDiagram g F G H mF mG mH) :=
  CokernelDiagram.colimitPointIso rc rh

/-- The colimit chart sends the chosen projection to the colimit of residual projections. -/
@[reassoc]
theorem compositionResidualColimitIso_π :
    cokernel.π (colim.map (Functor.whiskerLeft r
        (f.compositionObstructionTransformation g F G H mF mG mH hcomp))) ≫
        (f.compositionResidualColimitIso g F G H mF mG mH hsource hcomp r).hom =
      colim.map (Functor.whiskerLeft r
        (f.compositionResidualTransformation g F G H mF mG mH)) :=
  CokernelDiagram.π_colimitPointIso_hom rc rh

/-- The inverse chart retains the chosen projection of the comparison on colimits. -/
@[reassoc]
theorem compositionResidualColimitIso_π_inv :
    colim.map (Functor.whiskerLeft r
        (f.compositionResidualTransformation g F G H mF mG mH)) ≫
        (f.compositionResidualColimitIso g F G H mF mG mH hsource hcomp r).inv =
      cokernel.π (colim.map (Functor.whiskerLeft r
        (f.compositionObstructionTransformation g F G H mF mG mH hcomp))) :=
  CokernelDiagram.colimitMap_π_colimitPointIso_inv rc rh

/-- The existing isomorphism of chosen cokernel and residual diagrams induces one on colimits. -/
def compositionCokernelResidualColimitIso :
    colimit (r ⋙ f.compositionCokernelDiagram g F G H mF mG mH hcomp) ≅
      colimit (r ⋙ f.compositionResidualDiagram g F G H mF mG mH) :=
  (colim (J := J) (C := ModuleCat.{uM} R)).mapIso
    (isoWhiskerLeft r
      (f.compositionCokernelResidualNatIso g F G H mF mG mH hcomp hsource))

/-- The colimit isomorphism has the original residual chart on every selected object. -/
theorem compositionCokernelResidualColimitIso_sourceLeg (j : J) :
    colimit.ι (r ⋙ f.compositionCokernelDiagram g F G H mF mG mH hcomp) j ≫
        (f.compositionCokernelResidualColimitIso g F G H mF mG mH hsource hcomp r).hom =
      (f.compositionCokernelResidualNatIso g F G H mF mG mH hcomp hsource).hom.app
          (r.obj j) ≫
        colimit.ι (r ⋙ f.compositionResidualDiagram g F G H mF mG mH) j :=
  colimit.ι_map
    (isoWhiskerLeft r
      (f.compositionCokernelResidualNatIso g F G H mF mG mH hcomp hsource)).hom j

/-- Chosen cokernel projections and residual projections agree after the colimit chart. -/
theorem compositionCokernelResidualColimitIso_projection :
    colim.map (Functor.whiskerLeft r
        (f.compositionCokernelProjection g F G H mF mG mH hcomp)) ≫
        (f.compositionCokernelResidualColimitIso g F G H mF mG mH hsource hcomp r).hom =
      colim.map (Functor.whiskerLeft r
        (f.compositionResidualTransformation g F G H mF mG mH)) := by
  have h := congrArg ((Functor.whiskeringLeft J I (ModuleCat.{uM} R)).obj r).map
    (f.compositionCokernelProjection_residualNatIso g F G H mF mG mH hcomp hsource)
  have hh := congrArg ((colim (J := J) (C := ModuleCat.{uM} R)).map) h
  simpa only [Functor.map_comp] using hh

/-- Every compatible map on source colimits factors uniquely through the residual colimit. -/
def compositionResidualColimit_mapsEquiv (W : ModuleCat.{uM} R) :
    (colimit (r ⋙ f.compositionResidualDiagram g F G H mF mG mH) ⟶ W) ≃
      { k : colimit (r ⋙ (g.comp f).strictnessObstructionDiagram F H mF mH) ⟶ W //
        colim.map (Functor.whiskerLeft r
          (f.compositionObstructionTransformation g F G H mF mG mH hcomp)) ≫ k = 0 } :=
  CokernelDiagram.colimitCompatibleMapsEquiv rc rh W

include hsource in
/-- Vanishing of the residual colimit is detected by all compatible source-colimit maps. -/
theorem compositionResidualColimit_isZero_iff_maps :
    IsZero (colimit (r ⋙ f.compositionResidualDiagram g F G H mF mG mH)) ↔
      ∀ (W : ModuleCat.{uM} R)
        (k : colimit (r ⋙ (g.comp f).strictnessObstructionDiagram F H mF mH) ⟶ W),
        colim.map (Functor.whiskerLeft r
          (f.compositionObstructionTransformation g F G H mF mG mH hcomp)) ≫ k = 0 → k = 0 :=
  CokernelDiagram.colimit_isZero_iff_compatibleMaps rc rh

include hsource in
/-- Vanishing can also be tested by compatible source cocones before choosing their colimit. -/
theorem compositionResidualColimit_isZero_iff_cocones :
    IsZero (colimit (r ⋙ f.compositionResidualDiagram g F G H mF mG mH)) ↔
      ∀ (s : Cocone (r ⋙ (g.comp f).strictnessObstructionDiagram F H mF mH)),
        Functor.whiskerLeft r
          (f.compositionObstructionTransformation g F G H mF mG mH hcomp) ≫ s.ι = 0 →
        s.ι = 0 :=
  CokernelDiagram.colimit_isZero_iff_compatibleCocones rc rh

include hsource in
/-- The same universal vanishing test applies to the chosen-cokernel colimit. -/
theorem compositionCokernelColimit_isZero_iff_cocones :
    IsZero (colimit (r ⋙ f.compositionCokernelDiagram g F G H mF mG mH hcomp)) ↔
      ∀ (s : Cocone (r ⋙ (g.comp f).strictnessObstructionDiagram F H mF mH)),
        Functor.whiskerLeft r
          (f.compositionObstructionTransformation g F G H mF mG mH hcomp) ≫ s.ι = 0 →
        s.ι = 0 := by
  rw [← f.compositionResidualColimit_isZero_iff_cocones g F G H mF mG mH hsource hcomp r]
  constructor
  · intro h
    exact h.of_iso
      (f.compositionCokernelResidualColimitIso g F G H mF mG mH hsource hcomp r).symm
  · intro h
    exact h.of_iso
      (f.compositionCokernelResidualColimitIso g F G H mF mG mH hsource hcomp r)

end LinearMap
