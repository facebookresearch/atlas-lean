/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction.TermGenerators
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.TensorZeroOne

/-!
# Low-degree identifications for the pro-étale complex

Invertible term comparisons with their generator formulas determine the degree-zero and
degree-one identifications by the two low-degree exterior isomorphisms.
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

/-- The section maps of a module sheaf isomorphism and its inverse cancel. -/
theorem cancelInv {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {S : Sheaf J RingCat.{1}} {M N : SheafOfModules.{1} S} (e : M ≅ N) (U : Cᵒᵖ) (x : N.val.obj U) :
    (e.hom.val.app U).hom ((e.inv.val.app U).hom x) = x :=
  congrArg (fun k : N ⟶ N => (k.val.app U).hom x) e.inv_hom_id

attribute [local instance] SectionMaps.sectionRing SectionMaps.sectionModule

/-- Assemble the normalized pro-étale source from invertibility of all its canonical term maps. -/
def assemble (hinv : ∀ n, IsIso (termForward p K B X Y f PX PY SX SY E Q N Ω M D n)) :
    ProEtaleDeRhamSources.Source p K B X Y f PX PY SX SY E Q N Ω M D := by
  let terms (n : ℕ) := @asIso _ _ _ _ (termForward p K B X Y f PX PY SX SY E Q N Ω M D n) (hinv n)
  let Res := restrict Rp SX.regular σp
  let c₀ := LowDegrees.coeffZero SX.regular Mp Ωp
  let c₁ := LowDegrees.coeffOne SX.regular Mp Ωp
  refine { terms := terms, original_source := forward_unit p K B X Y f PX PY SX SY E Q N Ω M D,
           zero := Res.mapIso c₀ ≪≫ (terms 0).symm,
           one := terms 1 ≪≫ (Res.mapIso c₁).symm,
           zero_source := ?_, one_source := ?_ }
  · intro U m
    exact (cancelInv (terms 0) U ((Res.map c₀.hom).val.app U m)).trans
      (LowDegrees.coeffZero_unit SX.regular Mp Ωp U m)
  · intro U m w
    let t := generator SX.regular Mp Ωp U m w
    let w' := exteriorUnit SX.regular Ωp 1 U
      ((exteriorPower.oneEquiv (SX.regular.obj.obj U) ((Ωp).val.obj U)).symm w)
    let t' := generator SX.regular Mp (exterior SX.regular Ωp 1) U m w'
    have h : (c₁.hom.val.app U).hom t = t' := LowDegrees.coeffOne_unit SX.regular Mp Ωp U m w
    refine (congrArg (fun x => (c₁.inv.val.app U).hom x) (cancelInv (terms 1) U t')).trans ?_
    exact (congrArg (fun x => (c₁.inv.val.app U).hom x) h.symm).trans (cancelInv c₁.symm U t)

end MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction
