/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionResidualColimits
public import MathlibExt.CategoryTheory.Limits.CokernelDiagramCoefficients
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelCoefficientFamilies

/-!
# Coefficients on residual colimits

The existing coefficient transformations are ring actions on the chosen
cokernel and residual diagrams. Selecting filtration levels and taking
colimits transports these actions through the native additive functors.
The original residual isomorphism remains equivariant on colimits, with
the coefficient formula on every selected diagram leg.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uB uM uN uP uI vJ uJ

namespace LinearMap

variable {R : Type uR} [Ring R] {B : Type uB} [Ring B]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  {I : Type uI} [Preorder I]
  (F : I → Submodule R M) (G : I → Submodule R N) (H : I → Submodule R P)
  (mF : Monotone F) (mG : Monotone G) (mH : Monotone H)
  (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
  (θP : B →+* Module.End R P)
  (hθf : ∀ b, f.comp (θM b) = (θN b).comp f)
  (hθg : ∀ b, g.comp (θN b) = (θP b).comp g)
  (hF : ∀ b i, F i ≤ (F i).comap (θM b))
  (hG : ∀ b i, G i ≤ (G i).comap (θN b))
  (hH : ∀ b i, H i ≤ (H i).comap (θP b))
  (hsource : ∀ i, F i ≤ (G i).comap f) (hcomp : ∀ i, G i ≤ (H i).comap g)

local notation "qDiagram" => f.compositionCokernelDiagram g F G H mF mG mH hcomp
local notation "rDiagram" => f.compositionResidualDiagram g F G H mF mG mH
local notation "qOperator" => f.compositionCokernelCoefficientNatTrans g F G H mF mG mH
  θM θN θP hθf hθg hF hG hH hsource hcomp
local notation "rOperator" => f.compositionResidualCoefficientNatTrans g F G H mF mG mH
  θM θN θP hθf hθg hF hG hH hsource hcomp

/-- Coefficient transformations assemble into an endomorphism ring action
on the cokernel diagram. -/
def compositionCokernelDiagramCoefficient : B →+* End qDiagram where
  toFun b := End.of (qOperator b)
  map_one' := by
    apply End.ext
    exact f.compositionCokernelCoefficientNatTrans_one g F G H mF mG mH
      θM θN θP hθf hθg hF hG hH hsource hcomp
  map_mul' a b := by
    apply End.ext
    exact f.compositionCokernelCoefficientNatTrans_mul g F G H mF mG mH
      θM θN θP hθf hθg hF hG hH hsource hcomp a b
  map_zero' := by
    apply End.ext
    apply NatTrans.ext
    funext i
    change ModuleCat.ofHom
      (f.compositionCokernelCoefficientRepresentation g (F i) (G i) (H i) θM θN θP
        hθf hθg (fun b => hF b i) (fun b => hG b i) (fun b => hH b i)
        (hsource i) (hcomp i) 0) = 0
    rw [map_zero, ModuleCat.ofHom_zero]
  map_add' a b := by
    apply End.ext
    apply NatTrans.ext
    funext i
    let ρ := f.compositionCokernelCoefficientRepresentation g (F i) (G i) (H i)
      θM θN θP hθf hθg (fun c => hF c i) (fun c => hG c i) (fun c => hH c i)
      (hsource i) (hcomp i)
    change ModuleCat.ofHom (ρ (a + b)) = ModuleCat.ofHom (ρ a) + ModuleCat.ofHom (ρ b)
    rw [map_add, ModuleCat.ofHom_add]

/-- Coefficient transformations give the corresponding ring action on the residual diagram. -/
def compositionResidualDiagramCoefficient : B →+* End rDiagram where
  toFun b := End.of (rOperator b)
  map_one' := by
    apply End.ext
    apply NatTrans.ext
    funext i
    simp only [compositionResidualCoefficientNatTrans_app, map_one]
  map_mul' a b := by
    apply End.ext
    apply NatTrans.ext
    funext i
    simp only [NatTrans.comp_app, compositionResidualCoefficientNatTrans_app,
      compositionResidualCoefficientNatTrans_app, compositionResidualCoefficientNatTrans_app,
      map_mul]
  map_zero' := by
    apply End.ext
    apply NatTrans.ext
    funext i
    simp only [compositionResidualCoefficientNatTrans_app, map_zero, ModuleCat.ofHom_zero,
      NatTrans.app_zero]
  map_add' a b := by
    apply End.ext
    apply NatTrans.ext
    funext i
    rw [NatTrans.app_add, compositionResidualCoefficientNatTrans_app,
      compositionResidualCoefficientNatTrans_app, compositionResidualCoefficientNatTrans_app,
      map_add, ModuleCat.ofHom_add]

local notation "qAction" => f.compositionCokernelDiagramCoefficient g F G H mF mG mH
  θM θN θP hθf hθg hF hG hH hsource hcomp
local notation "rAction" => f.compositionResidualDiagramCoefficient g F G H mF mG mH
  θM θN θP hθf hθg hF hG hH hsource hcomp

/-- The ring action on the cokernel diagram has the existing coefficient transformation as value. -/
@[simp]
theorem compositionCokernelDiagramCoefficient_asHom (b : B) :
    (qAction b).asHom = qOperator b := rfl

/-- The residual diagram action has the existing residual coefficient transformation as value. -/
@[simp]
theorem compositionResidualDiagramCoefficient_asHom (b : B) :
    (rAction b).asHom = rOperator b := rfl

variable {J : Type uJ} [Category.{vJ} J] (r : J ⥤ I)
  [HasColimitsOfShape J (ModuleCat.{uM} R)]

/-- Selecting levels and taking colimits gives a coefficient action on the cokernel colimit. -/
def compositionCokernelCoefficientColimit : B →+* End (colimit (r ⋙ qDiagram)) :=
  (colim.mapEndRingHom (r ⋙ qDiagram)).comp
    ((((Functor.whiskeringLeft J I (ModuleCat.{uM} R)).obj r).mapEndRingHom qDiagram).comp
      qAction)

/-- The same two additive functors transport the residual diagram's coefficient action. -/
def compositionResidualCoefficientColimit : B →+* End (colimit (r ⋙ rDiagram)) :=
  (colim.mapEndRingHom (r ⋙ rDiagram)).comp
    ((((Functor.whiskeringLeft J I (ModuleCat.{uM} R)).obj r).mapEndRingHom rDiagram).comp
      rAction)

/-- Every chosen-cokernel colimit leg intertwines the original coefficient operator. -/
theorem compositionCokernelCoefficientColimit_sourceLeg (b : B) (j : J) :
    colimit.ι (r ⋙ qDiagram) j ≫
        (f.compositionCokernelCoefficientColimit g F G H mF mG mH
          θM θN θP hθf hθg hF hG hH hsource hcomp r b).asHom =
      (qOperator b).app (r.obj j) ≫ colimit.ι (r ⋙ qDiagram) j :=
  colimit.ι_map (Functor.whiskerLeft r (qOperator b)) j

/-- Residual colimit legs satisfy the corresponding coefficient formula. -/
theorem compositionResidualCoefficientColimit_sourceLeg (b : B) (j : J) :
    colimit.ι (r ⋙ rDiagram) j ≫
        (f.compositionResidualCoefficientColimit g F G H mF mG mH
          θM θN θP hθf hθg hF hG hH hsource hcomp r b).asHom =
      (rOperator b).app (r.obj j) ≫ colimit.ι (r ⋙ rDiagram) j :=
  colimit.ι_map (Functor.whiskerLeft r (rOperator b)) j

/-- The chosen-cokernel/residual colimit chart is equivariant for these coefficient actions. -/
theorem compositionCokernelResidualColimitIso_coefficient (b : B) :
    (f.compositionCokernelCoefficientColimit g F G H mF mG mH
        θM θN θP hθf hθg hF hG hH hsource hcomp r b).asHom ≫
        (f.compositionCokernelResidualColimitIso g F G H mF mG mH hsource hcomp r).hom =
      (f.compositionCokernelResidualColimitIso g F G H mF mG mH hsource hcomp r).hom ≫
        (f.compositionResidualCoefficientColimit g F G H mF mG mH
          θM θN θP hθf hθg hF hG hH hsource hcomp r b).asHom := by
  have h := congrArg ((Functor.whiskeringLeft J I (ModuleCat.{uM} R)).obj r).map
    (f.compositionCokernelResidualNatIso_coefficient g F G H mF mG mH
      θM θN θP hθf hθg hF hG hH hsource hcomp b)
  have hh := congrArg ((colim (J := J) (C := ModuleCat.{uM} R)).map) h
  simpa only [Functor.map_comp] using hh

end LinearMap
