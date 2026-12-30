/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.OriginalRingInverseSquare

/-!
# Base change on representables

On each original étale object, the site comparison has the prescribed Yoneda component.
-/

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry
open AnalyticProperSmoothSources GeneralPadicCoefficientFields AnalyticProEtaleCoefficientSources
open AnalyticDiamondEtaleSites WantedExt.AlgebraicGeometry.RelativeDeRhamSources

example (p : ℕ) [Fact p.Prime] (K : BaseField p) (B : BaseRealization p K)
    (X Y : Over B.analytic) (f : X ⟶ Y)
    (PX : AnalyticProObjectSites.PointRealization p X.left)
    (PY : AnalyticProObjectSites.PointRealization p Y.left)
    [(etaleInclusion p X.left).IsContinuous
      (analyticEtaleTopology p X.left) (proTopology p X.left PX)]
    [(etaleInclusion p Y.left).IsContinuous
      (analyticEtaleTopology p Y.left) (proTopology p Y.left PY)]
    [((etaleInclusion p X.left).sheafPushforwardContinuous CommRingCat.{1}
      (analyticEtaleTopology p X.left) (proTopology p X.left PX)).IsRightAdjoint]
    [((etaleInclusion p Y.left).sheafPushforwardContinuous CommRingCat.{1}
      (analyticEtaleTopology p Y.left) (proTopology p Y.left PY)).IsRightAdjoint]
    (E : EtaleBaseChangeSource p f.left) (Q : ProBaseChangeSource p f.left E)
    [E.functor.IsContinuous (analyticEtaleTopology p Y.left) (analyticEtaleTopology p X.left)]
    [(E.functor.sheafPushforwardContinuous CommRingCat.{1}
      (analyticEtaleTopology p Y.left) (analyticEtaleTopology p X.left)).IsRightAdjoint]
    [Q.functor.IsContinuous (proTopology p Y.left PY) (proTopology p X.left PX)]
    [(Q.functor.sheafPushforwardContinuous CommRingCat.{1}
      (proTopology p Y.left PY) (proTopology p X.left PX)).IsRightAdjoint]
    (h : RelativeScope p B X Y f) (U : AnalyticProObjectSites.Etale p Y.left) :
    ((originalRingInverseSquare p K B X Y f PX PY E Q h).site.hom.app U).unop.hom =
      Q.yoneda.inv.app (op U) := rfl
