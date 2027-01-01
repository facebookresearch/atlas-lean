/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OpenModuleBaseChange
import MathlibExt.AlgebraicGeometry.DerivedPullbackCoherence
import MathlibExt.AlgebraicGeometry.DivisorPullbackTensors
import MathlibExt.AlgebraicGeometry.MarkedEvaluationTangentChainRule
import MathlibExt.AlgebraicGeometry.SheafTensorSections
import MathlibExt.AlgebraicGeometry.SphericalTwists.TwistComparison

/-!
# Pulling back the subset tensors in a Deligne pairing

The empty product uses the canonical pullback of the unit module. For nonempty products the
binary comparison respects sections on each open contained in the inverse image.
-/

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries DeligneSymbolModels GenericSectionMaps RelativeDeterminantPairings
open AlgebraicLineBundleFamilies ModuleTensorPullbackSections OpenDeligneSymbolSources
open DeterminantPullbackCoherence MarkedHomEvaluationDifferentials

namespace MathlibExt.AlgebraicGeometry.OpenDeligneSymbolSources

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{0}} {m : ℕ}

private abbrev productFamily (L : Fin m → X.Modules) (l : List (Fin m)) :=
  l.foldr (fun i M => moduleTensor X (L i) M) (structureModule X)

variable (j : Y ⟶ X) (L : Fin m → X.Modules)

private def productIso : ∀ l : List (Fin m),
    (Scheme.Modules.pullback j).obj (productFamily L l) ≅ productFamily (pullbackLines j L) l
  | [] => @asIso _ _ _ _ (UnitComparison.pUnit j) (UnitComparison.isIso_pUnit j)
  | i :: l => (nativePullbackTensor j).comparison (L i) (productFamily L l) ≪≫
      NativeTensorComparisons.tensorIso (Iso.refl _) (productIso l)

private lemma productIso_section (V : X.Opens) (W : Y.Opens) (h : W ≤ j ⁻¹ᵁ V)
    (s : ∀ i, Γ(L i, V)) (l : List (Fin m)) :
    (productIso j L l).hom.app W
        (localPullbackOn j (productFamily L l) V W h (sectionTensor L V s l)) =
      sectionTensor (pullbackLines j L) W (fun i => localPullbackOn j (L i) V W h (s i)) l := by
  induction l with
  | nil => exact UnitComparison.pUnit_app j h
  | cons i l ih =>
    let P := productFamily L l
    let a := (productIso j L l).hom
    let x := localPullbackOn j (L i) V W h (s i)
    let y := localPullbackOn j P V W h (sectionTensor L V s l)
    have e := (nativePullbackTensor j).local_normalization (L i) P V W h (s i)
      (sectionTensor L V s l)
    have z := SheafTensorSections.tensorMap_tensorSection Y _ _ W
      (𝟙 ((Scheme.Modules.pullback j).obj (L i))) a x y
    refine (congrArg (fun t => (LineBundleTaskContracts.tensorMap
      (𝟙 ((Scheme.Modules.pullback j).obj (L i))) a).app W t) e).trans ?_
    refine z.trans ?_
    exact congrArg (fun t => MetrizedFibrePowerModels.tensorSectionAt
      (pullbackLines j L i) (productFamily (pullbackLines j L) l) W x t) ih

private def singleIso {M : X.Modules} {N : Y.Modules}
    (e : (Scheme.Modules.pullback j).obj M ≅ N) :
    pulledComplex j ((CochainComplex.singleFunctor X.Modules 0).obj M) ≅
      (CochainComplex.singleFunctor Y.Modules 0).obj N :=
  (HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback j) (.up ℤ) 0).app M ≪≫
    (CochainComplex.singleFunctor Y.Modules 0).mapIso e

private lemma singleIso_zero {M : X.Modules} {N : Y.Modules}
    (e : (Scheme.Modules.pullback j).obj M ≅ N) : HEq ((singleIso j e).hom.f 0) e.hom := by
  apply heq_of_eq
  change (𝟙 _ ≫ e.hom) = _
  exact Category.id_comp _

variable [FourierMukai.HasDerivedPullbacks.{0}]

set_option linter.concreteInstances false in
private def openTensor (f : X ⟶ Y) (U : Y.Opens) : OpenSubsetPullback f L U where
  subset t := productIso (f ⁻¹ᵁ U).ι L (t.sort (· ≤ ·))
  normalized t V W h s := by
    simp only [pb_eq]
    exact productIso_section (f ⁻¹ᵁ U).ι L V W h s (t.sort (· ≤ ·))
  single t := singleIso (f ⁻¹ᵁ U).ι (productIso (f ⁻¹ᵁ U).ι L (t.sort (· ≤ ·)))
  singleAtZero t := singleIso_zero (f ⁻¹ᵁ U).ι (productIso (f ⁻¹ᵁ U).ι L (t.sort (· ≤ ·)))
  counit t := by infer_instance

end MathlibExt.AlgebraicGeometry.OpenDeligneSymbolSources

namespace WantedExt.AlgebraicGeometry.DeligneCubicalModels

variable [FourierMukai.HasDerivedPullbacks.{0}] [FourierMukai.HasDerivedPushforwards.{0}]

-- The geometric scope is part of the requested interface. Open base change and the tensor
-- comparison themselves require no flatness, projectivity or dimension hypothesis on f.
set_option linter.concreteInstances false in
/-- Native open mates and tensor/cochain comparisons are constructed on the original source. -/
public def openSources {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ)
    (scope : RelativeScope f n) (L : Fin (n+1) → X.Modules) (U : Y.Opens) : OpenSources f L U where
  pullbacks := WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants.derivedPullbackCoherence
  baseChange := derivedOpenBaseChange f U
  tensor := openTensor L f U

end WantedExt.AlgebraicGeometry.DeligneCubicalModels
