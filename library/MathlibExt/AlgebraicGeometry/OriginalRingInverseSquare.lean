/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticProperSmoothSources
public import MathlibExt.CategoryTheory.RingedComplexInverseImageSources

/-!
# The ring inverse-image square for analytic étale and pro-étale base change

For a proper smooth map in the relative de Rham setting, the given continuous
base-change functors and inclusions with their sheaf adjunctions yield an
isomorphism of inverse images of ring sheaves compatible with both composite units.
The relative scope fixes the geometric setting; the square needs no further
geometric assumptions once the functors and adjunctions are given.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeDeRhamSources

open CategoryTheory
open MathlibExt.AlgebraicGeometry
open AnalyticProperSmoothSources GeneralPadicCoefficientFields AnalyticProEtaleCoefficientSources
open MathlibExt.CategoryTheory.RingedComplexInverseImageSources

variable (p : ℕ) [Fact p.Prime] (K : BaseField p) (B : BaseRealization p K)
  (X Y : Over B.analytic) (f : X ⟶ Y)
  (PX : AnalyticProObjectSites.PointRealization p X.left)
  (PY : AnalyticProObjectSites.PointRealization p Y.left)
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
  (E : EtaleBaseChangeSource p f.left) (Q : ProBaseChangeSource p f.left E)
  [E.functor.IsContinuous (AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)]
  [(E.functor.sheafPushforwardContinuous CommRingCat.{1}
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)).IsRightAdjoint]
  [Q.functor.IsContinuous (proTopology p Y.left PY) (proTopology p X.left PX)]
  [(Q.functor.sheafPushforwardContinuous CommRingCat.{1}
    (proTopology p Y.left PY) (proTopology p X.left PX)).IsRightAdjoint]

/-- Every original ring unit and every full-pro presentation is retained by this source square. -/
public def originalRingInverseSquare (h : RelativeScope p B X Y f) :
  RingSquare (J₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (T₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)
    (J₂ := proTopology p Y.left PY) (T₂ := proTopology p X.left PX)
    E.functor Q.functor (etaleInclusion p Y.left) (etaleInclusion p X.left) := by
  -- The relative scope is part of the interface, not needed once E and Q are supplied.
  let _scope := h
  let ι := ObjectProperty.fullyFaithfulι (AnalyticProObjectSites.IsProEtaleObject p X.left)
  let site : etaleInclusion p Y.left ⋙ Q.functor ≅ E.functor ⋙ etaleInclusion p X.left :=
    (ι.op.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (opOpEquivalence _).inverse (NatIso.op Q.yoneda.symm))
  let J₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left
  let T₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left
  let J₂ := proTopology p Y.left PY
  let T₂ := proTopology p X.left PX
  letI := Functor.isContinuous_comp (etaleInclusion p Y.left) Q.functor J₁ J₂ T₂
  letI := Functor.isContinuous_comp E.functor (etaleInclusion p X.left) J₁ T₁ T₂
  let push := Functor.sheafPushforwardContinuousIso site.symm CommRingCat.{1} J₁ T₂
  let adj₁ := (E.functor.sheafAdjunctionContinuous CommRingCat.{1} J₁ T₁).comp
    ((etaleInclusion p X.left).sheafAdjunctionContinuous CommRingCat.{1} T₁ T₂)
  let adj₂ := ((etaleInclusion p Y.left).sheafAdjunctionContinuous CommRingCat.{1} J₁ J₂).comp
    (Q.functor.sheafAdjunctionContinuous CommRingCat.{1} J₂ T₂)
  refine ⟨site, (conjugateIsoEquiv adj₁ adj₂).symm push, ?_⟩
  intro S U a
  exact congrArg (fun g => (g.hom.app U).hom a)
    (unit_conjugateEquiv_symm adj₁ adj₂ push.hom S).symm

end WantedExt.AlgebraicGeometry.RelativeDeRhamSources
