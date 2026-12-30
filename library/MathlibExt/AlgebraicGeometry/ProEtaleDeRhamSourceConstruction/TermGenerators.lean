/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction.TermMap

/-!
# Normalization on original coefficient sections

The étale term isomorphism cancels its inverse on the specified coefficient unit. The remaining
maps compute by the tensor and exterior sheafification unit formulas.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction
open SheafOfModules.InverseImage

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry
open AnalyticTateAdicModels AnalyticProperSmoothSources GeneralPadicCoefficientFields
open QualifiedStructuralPeriodSites AnalyticProEtaleCoefficientSources AnalyticPeriodPullbackSources
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
open MathlibExt.CategoryTheory.RingedComplexInverseImageSources

variable (p : ℕ) [Fact p.Prime] (K : BaseField p) (B : BaseRealization p K)
  (X Y : Over B.analytic) (f : X ⟶ Y)
  (PX : AnalyticProObjectSites.PointRealization p X.left)
  (PY : AnalyticProObjectSites.PointRealization p Y.left)
  [HasSheafify (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left) CommRingCat.{1}]
  [HasSheafify (AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left) CommRingCat.{1}]
  [HasSheafify (proTopology p X.left PX) CommRingCat.{1}]
  [HasSheafify (proTopology p Y.left PY) CommRingCat.{1}]
  [(etaleInclusion p X.left).IsContinuous
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left) (proTopology p X.left PX)]
  [(etaleInclusion p Y.left).IsContinuous
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left) (proTopology p Y.left PY)]
  [((etaleInclusion p X.left).sheafPushforwardContinuous CommRingCat.{1}
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)
    (proTopology p X.left PX)).IsRightAdjoint]
  [((etaleInclusion p Y.left).sheafPushforwardContinuous CommRingCat.{1}
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (proTopology p Y.left PY)).IsRightAdjoint]
  [IsIso (constantInverseMap (J := AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)
    (T := proTopology p X.left PX) (etaleInclusion p X.left) (WittVector p
        (BaseField.residueField p K)))]
  [IsIso (constantInverseMap (J := AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (T := proTopology p Y.left PY) (etaleInclusion p Y.left) (WittVector p
        (BaseField.residueField p K)))]
  [HasSheafify (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left) AddCommGrpCat.{1}]
  [(AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left).WEqualsLocallyBijective
      AddCommGrpCat.{1}]
  [HasSheafify (proTopology p X.left PX) AddCommGrpCat.{1}]
  [(proTopology p X.left PX).WEqualsLocallyBijective AddCommGrpCat.{1}]
  (SX : QualifiedStructuralPeriodSites.Source p K B X PX)
  (SY : QualifiedStructuralPeriodSites.Source p K B Y PY)
  (E : EtaleBaseChangeSource p f.left) (Q : ProBaseChangeSource p f.left E)
  [E.functor.IsContinuous (AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)]
  [(E.functor.sheafPushforwardContinuous CommRingCat.{1}
      (AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)).IsRightAdjoint]
  [Q.functor.IsContinuous (proTopology p Y.left PY) (proTopology p X.left PX)]
  [(Q.functor.sheafPushforwardContinuous CommRingCat.{1} (proTopology p Y.left PY)
      (proTopology p X.left PX)).IsRightAdjoint]
  (N : RingSquare (J₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (T₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)
    (J₂ := proTopology p Y.left PY) (T₂ := proTopology p X.left PX)
    E.functor Q.functor (etaleInclusion p Y.left) (etaleInclusion p X.left))

local notation "Je" => AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left
local notation "Jp" => proTopology p X.left PX
local notation "Ye" => AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left
local notation "Yp" => proTopology p Y.left PY
local notation "νX" => etaleInclusion p X.left
local notation "νY" => etaleInclusion p Y.left
local notation "OeX" => regularEtale p X.left SX.regularSheaf
local notation "OeY" => regularEtale p Y.left SY.regularSheaf
local notation "σe" => AnalyticRelativeDeRhamSources.relativeScalar p f.left E SX.regularSheaf
    SY.regularSheaf
local notation "σp" => ProEtaleDeRhamSources.relativeScalar p K B X Y f PX PY SX SY E Q N

variable (Ω : AnalyticRelativeDeRhamSources.DifferentialSource p f.left SX.regularSheaf)
  (M : AnalyticRelativeDeRhamSources.BaseCoefficientInput p f.left SX.regularSheaf Ω)

variable [(modulePushforward (etaleInclusion p X.left) (regularEtale p X.left SX.regularSheaf)
  SX.regular (ProEtaleDeRhamSources.originalUnit p K B X PX SX)).IsRightAdjoint]

variable (D : AnalyticRelativeDeRhamSources.FilteredDeRhamSource p f.left E SX.regularSheaf
    SY.regularSheaf Ω M)
  [(modulePushforward (etaleInclusion p X.left)
    (inverseRing (J := AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
      (T := AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left) E.functor
          (regularEtale p Y.left SY.regularSheaf))
    (inverseRing (J := proTopology p Y.left PY) (T := proTopology p X.left PX) Q.functor
      (inverseRing (J := AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left) (T
          := proTopology p Y.left PY)
        (etaleInclusion p Y.left) (regularEtale p Y.left SY.regularSheaf)))
    (transferScalar (J₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
      (T₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)
      (J₂ := proTopology p Y.left PY) (T₂ := proTopology p X.left PX)
      E.functor Q.functor (etaleInclusion p Y.left) (etaleInclusion p X.left) N
        (regularEtale p Y.left SY.regularSheaf))).IsRightAdjoint]
variable [(cochainTransfer (J₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (T₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)
    (J₂ := proTopology p Y.left PY) (T₂ := proTopology p X.left PX)
    E.functor Q.functor (etaleInclusion p Y.left) (etaleInclusion p X.left) N
      (regularEtale p Y.left SY.regularSheaf)).PreservesMonomorphisms]

open ProEtaleDeRhamSources MathlibExt.CategoryTheory.NativeFilteredDeRhamOutputs

local notation "Tmod" => moduleTransfer (J₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p
    Y.left)
  (T₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)
  (J₂ := proTopology p Y.left PY) (T₂ := proTopology p X.left PX)
  E.functor Q.functor (etaleInclusion p Y.left) (etaleInclusion p X.left) N
  (regularEtale p Y.left SY.regularSheaf)

open MathlibExt.CategoryTheory.RingSheafModuleTensors SheafOfModules.InverseImage.SectionMaps
local notation "ψ" => transferScalar (J₁ := Ye) (T₁ := Je) (J₂ := Yp) (T₂
    := Jp) E.functor Q.functor νY νX N OeY
local notation "Re" => AnalyticRelativeDeRhamSources.relativeRing p f.left E SY.regularSheaf
local notation "Rp" => ProEtaleDeRhamSources.relativeRing p K B X Y f PX PY SY E Q
local notation "φX" => ProEtaleDeRhamSources.originalUnit p K B X PX SX
local notation "Mp" => coefficient p K B X Y f PX SX Ω M
local notation "Ωp" => forms p K B X Y f PX SX Ω
local notation "Dp" => native p K B X Y f PX PY SX SY E Q N Ω M D

private theorem unit_after_source_iso {A B : Type*} [Category* A] [Category* B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) {X Z : A} {Y : B} (e : X ≅ Z) (m : Z ⟶ R.obj Y) :
    e.inv ≫ adj.unit.app X ≫ R.map (L.map e.hom ≫ (adj.homEquiv _ _).symm m) = m := by
  rw [← adj.homEquiv_unit, adj.homEquiv_naturality_left, Equiv.apply_symm_apply, e.inv_hom_id_assoc]

attribute [local instance] SectionMaps.sectionRing SectionMaps.sectionModule

/-- The term comparison sends each original coefficient unit to the prescribed tensor and exterior
generator. -/
theorem forward_unit (n : ℕ) (U : (AnalyticProObjectSites.Etale p X.left)ᵒᵖ)
    (m : M.module.val.obj U)
    (w₀ : ⋀[(regularEtale p X.left SX.regularSheaf).obj.obj U]^n (Ω.oneForms.val.obj U)) :
    ((termForward p K B X Y f PX PY SX SY E Q N Ω M D n).val.app
        ((etaleInclusion p X.left).op.obj U)).hom
      (originalCoefficientUnit p K B X Y f PX PY SX SY E Q N Ω M D n U m w₀) =
    (show ((restrict (relativeRing p K B X Y f PX PY SY E Q) SX.regular
      (relativeScalar p K B X Y f PX PY SX SY E Q N)).obj
        (tensor SX.regular (coefficient p K B X Y f PX SX Ω M)
          (exterior SX.regular (forms p K B X Y f PX SX Ω) n))).val.obj
              ((etaleInclusion p X.left).op.obj U) from
      generator SX.regular (coefficient p K B X Y f PX SX Ω M)
        (exterior SX.regular (forms p K B X Y f PX SX Ω) n) ((etaleInclusion p X.left).op.obj U)
          (inverseUnitSemilinear p K B X PX SX M.module U m)
          (exteriorUnit SX.regular (forms p K B X Y f PX SX Ω) n
              ((etaleInclusion p X.left).op.obj U)
            (ExteriorAlgebra.powMapₛₗ n (scalarApp (G := νX) (R := SX.regular) φX U)
              (inverseUnitSemilinear p K B X PX SX Ω.oneForms U) w₀))) := by
  let adj := moduleAdjunction νX OeX SX.regular φX
  let g := adj.unit.app M.module
  let h := adj.unit.app Ω.oneForms
  let w := wedgePush (G := νX) (φ := φX) (M := Ω.oneForms) (P := Ωp) h n
  let b := tensorPush (G := νX) (φ := φX) (M := M.module) (N := exterior OeX Ω.oneForms n)
    (P := Mp) (Q := exterior SX.regular Ωp n) g w
  let a := restrictPush (G := νX) (φ := φX) ψ σe σp
    (scalar_square p K B X Y f PX PY SX SY E Q N)
    (M := tensor OeX M.module (exterior OeX Ω.oneForms n))
    (P := tensor SX.regular Mp (exterior SX.regular Ωp n)) b
  let rel := moduleAdjunction νX (inverseRing (J := Ye) (T := Je) E.functor OeY)
    (inverseRing (J := Yp) (T := Jp) Q.functor (inverseRing (J := Ye) (T := Yp) νY OeY)) ψ
  let e := D.terms n
  let we := exteriorUnit OeX Ω.oneForms n U w₀
  let x₀ : ((restrict Re OeX σe).obj (tensor OeX M.module (exterior OeX Ω.oneForms n))).val.obj U :=
    generator OeX M.module (exterior OeX Ω.oneForms n) U m we
  have hc := unit_after_source_iso rel e a
  have h₁ := congrArg (fun k : _ ⟶ _ => (SheafOfModules.Hom.val k).app U x₀) hc
  refine h₁.trans ?_
  refine (tensorPush_unit (G := νX) (φ := φX) (M := M.module) (N := exterior OeX Ω.oneForms n)
    (P := Mp) (Q := exterior SX.regular Ωp n) g w U m we).trans ?_
  exact congrArg (generator SX.regular Mp (exterior SX.regular Ωp n) _ (sectionMap g U m))
    (wedgePush_unit (G := νX) (φ := φX) (M := Ω.oneForms) (P := Ωp) h n U w₀)

end MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction
