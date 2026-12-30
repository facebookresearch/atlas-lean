/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSources

/-!
# The scalar square for the relative de Rham transfer

The square for the structural and relative scalar maps follows from the defining mate for the
structural map and naturality of the ring adjunction unit.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction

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

omit [HasSheafify Je AddCommGrpCat.{1}] [(Je).WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasSheafify Jp AddCommGrpCat.{1}] [(Jp).WEqualsLocallyBijective AddCommGrpCat.{1}] in
/-- The structural and relative scalar units commute with both relative scalar homomorphisms. -/
theorem scalar_square :
    transferScalar (J₁ := Ye) (T₁ := Je) (J₂ := Yp) (T₂ := Jp) E.functor Q.functor νY νX N OeY ≫
      ((νX).sheafPushforwardContinuous CommRingCat.{1} Je Jp).map σp =
    σe ≫ ProEtaleDeRhamSources.originalUnit p K B X PX SX := by
  have hσ : σp = N.ordinary.hom.app OeY ≫ ((νX).sheafPullback CommRingCat.{1} Je Jp).map σe :=
    Equiv.symm_apply_apply _ _
  let push := (νX).sheafPushforwardContinuous CommRingCat.{1} Je Jp
  let pull := (νX).sheafPullback CommRingCat.{1} Je Jp
  let e := N.ordinary.app OeY
  let η := ((νX).sheafAdjunctionContinuous CommRingCat.{1} Je Jp).unit
  change (η.app _ ≫ push.map e.inv) ≫ push.map σp = σe ≫ η.app _
  have hcancel : e.inv ≫ σp = pull.map σe := by
    exact hσ ▸ e.inv_hom_id_assoc _
  exact (Category.assoc _ _ _).trans ((congrArg (η.app _ ≫ ·)
    ((push.map_comp e.inv σp).symm.trans (congrArg push.map hcancel))).trans
    (η.naturality σe).symm)

end MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction
