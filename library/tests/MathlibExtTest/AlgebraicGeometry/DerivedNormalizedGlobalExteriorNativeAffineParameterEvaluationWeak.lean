/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorNativeAffineParameterEvaluationWeak
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence

/-!
# Tests for the evaluation of a derived stack at its affine parameters

The evaluator sends a constant family to its value at the augmentation, and it is bijective on path
components. The one-point prestack is a derived stack, so the hypotheses can be satisfied.
-/

namespace MathlibExtTest.AlgebraicGeometry.DerivedNormalizedGlobalExteriorNativeAffineParameterEvaluationWeak

open CategoryTheory Limits Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
open WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
open scoped Simplicial SSet.modelCategoryQuillen

universe u

variable {k : Type u} [CommRing k] (Q : AlgebraReplacementFunctor k)

-- The evaluator sends the constant family of a natural map to its value at the augmentation.
example (F : Prestack k) (A : SAlg k) (g : affineMapping k Q A ⟶ F) (n : SimplexCategoryᵒᵖ) :
    ((affineParameterPoint Q F).app A).app n
        (Functor.HomObj.ofNatTrans ((toSimplicial k).map g)) =
      (g.app A).app n (ULift.up (Functor.HomObj.ofNatTrans (Q.augmentation.app A))) := rfl

-- The evaluator is bijective on path components.
example (X : DerivedStack Q) (A : SAlg k) :
    Function.Bijective (TopCat.zerothHomotopyMap
      (SSet.toTop.map ((affineParameterPoint Q X.functor).app A))) :=
  ((isWeakHomotopyEquivalence_iff_bijective _).1
    (native_affine_parameter_evaluation_weak k Q X A)).1

/-- The one-point prestack. -/
private def point (k : Type u) [CommRing k] : Prestack k := (Functor.const _).obj Δ[0]

private def toPoint (Y : Prestack k) : Y ⟶ point k where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem toPoint_unique {Y : Prestack k} (f g : Y ⟶ point k) : f = g :=
  NatTrans.ext (funext fun _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem weakEquivalence_of_isIso {K L : SSet.{u + 1}} (f : K ⟶ L) [IsIso f] :
    WeakEquivalence f :=
  (isDeformationRetract_of_anodyne f (.of_isIso f)).weakEquivalence

private theorem subsingleton_mapping_point (Y : Prestack k) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((mapping k Y (point k)).obj n) := by
  refine ⟨fun a b ↦ Functor.HomObj.ext (funext fun m ↦ funext fun f ↦ ?_)⟩
  refine NatTrans.ext (funext fun B ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact stdSimplex_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-- The one-point prestack is a derived stack. -/
private def pointStack : DerivedStack Q where
  functor := point k
  kan _ := (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 Δ[0])
    SSet.stdSimplex.isTerminalObj₀).2
      ((HomotopicalAlgebra.fibration_iff _).2 (MorphismProperty.rlp_of_isIso _ _))
  map_weak _ _ := weakEquivalence_of_isIso (𝟙 _)
  fibrant _ B _ _ _ := ⟨toPoint B, toPoint_unique _ _⟩
  hyperdescent U V f _ := by
    have (n : SimplexCategoryᵒᵖ) :
        IsIso ((((mappingBifunctor k).map f.op).app (point k)).app n) := by
      rw [isIso_iff_bijective]
      have := subsingleton_mapping_point U.functor n
      have := subsingleton_mapping_point V.functor n
      exact ⟨fun _ _ _ ↦ Subsingleton.elim (α := (mapping k V.functor (point k)).obj n) _ _,
        fun _ ↦ ⟨Functor.HomObj.ofNatTrans ((toSimplicial k).map (toPoint V.functor)),
          Subsingleton.elim (α := (mapping k U.functor (point k)).obj n) _ _⟩⟩
    have : IsIso (((mappingBifunctor k).map f.op).app (point k)) :=
      NatIso.isIso_of_isIso_app _
    exact weakEquivalence_of_isIso _

-- The theorem applies to the one-point stack.
example (A : SAlg k) : WeakEquivalence ((affineParameterPoint Q (point k)).app A) :=
  native_affine_parameter_evaluation_weak k Q (pointStack Q) A

end MathlibExtTest.AlgebraicGeometry.DerivedNormalizedGlobalExteriorNativeAffineParameterEvaluationWeak
