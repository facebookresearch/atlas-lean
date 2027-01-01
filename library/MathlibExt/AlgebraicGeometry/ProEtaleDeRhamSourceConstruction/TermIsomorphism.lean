/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction.TermMap
public import MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction.FiniteLimits
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.RelativeExteriorTensor
public import MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction.ScalarSquare
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.RelativeTransfer
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.TensorTransfer
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ExteriorTransfer

/-!
# The normalized pro-étale term map is invertible

Apply the ringed-site comparison to the structural and relative rings. The remaining factor is
the image of the supplied étale term isomorphism.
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

open SheafOfModules.InverseImage
local notation "re0" => inverseRing (J := Ye) (T := Je) E.functor OeY
local notation "rp0" => inverseRing (J := Yp) (T := Jp) Q.functor (inverseRing (J := Ye) (T
    := Yp) νY OeY)

/-- Every normalized comparison from a transferred coefficient cochain term is an isomorphism. -/
theorem termForward_isIso (n : ℕ) : IsIso (termForward p K B X Y f PX PY SX SY E Q N Ω M D n) := by
  let hf := MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction.flat p X.left
  let hl := MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction.lex p X.left PX
  let hp : PreservesFiniteProducts ((νX).sheafPullback (Type 1) Je Jp) := inferInstance
  have hφ : ringArrow νX OeX SX.regular (Iso.refl _) = φX := by
    change _ ≫ ((νX).sheafPushforwardContinuous CommRingCat.{1} Je Jp).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  let sq := scalar_square p K B X Y f PX PY SX SY E Q N
  let c := relativeComparison νX OeX SX.regular φX M.module Ω.oneForms n re0 rp0 ψ σe σp sq
  have hc : IsIso c := relativeComparison_isIso νX OeX SX.regular φX (Iso.refl _) hφ
    M.module Ω.oneForms n re0 rp0 ψ (N.ordinary.symm.app OeY) rfl σe σp sq
  change IsIso ((Tmod).map (D.terms n).hom ≫ c)
  exact (((Tmod).mapIso (D.terms n)) ≪≫ @asIso _ _ _ _ c hc).isIso_hom

end MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction
