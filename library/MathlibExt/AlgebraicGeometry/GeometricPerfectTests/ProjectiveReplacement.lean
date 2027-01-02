/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.CellSuccessor
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.FirstStage
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.TowerResolution
public import Mathlib.CategoryTheory.Functor.OfSequence

/-! # Projective replacements of right DG modules by a sequence of cell attachments -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleColimits

namespace MathlibExt.CategoryTheory.DGModuleCells

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} (M : RightModule k C)

private def stage : ℕ → Over M
  | 0 => Over.mk (firstAugmentation M)
  | t + 1 => Over.mk (nextAugmentation (stage t).hom)

private def transition (t : ℕ) : (stage M t).left ⟶ (stage M (t + 1)).left :=
  inclusion (stage M t).hom

private def diagram : ℕ ⥤ RightModule k C := Functor.ofSequence (transition M)

private theorem transition_eq (t : ℕ) : (diagram M).map (homOfLE (Nat.le_succ t)) =
    transition M t := Functor.ofSequence_map_homOfLE_succ _ _

private def augmented : Cocone (diagram M) where
  pt := M
  ι := NatTrans.ofSequence (fun t ↦ (stage M t).hom) (fun t ↦ by
    rw [transition_eq]
    exact (SmallObject.ιFunctorObj_πFunctorObj cells (stage M t).hom).trans
      (Category.comp_id (stage M t).hom).symm)

private theorem step_lifts (t : ℕ) {A B : RightModule k C} (q : A ⟶ B)
    (hq : IsModuleTrivialFibration q) :
    HasLiftingProperty ((diagram M).map (homOfLE (Nat.le_succ t))) q :=
  (transition_eq M t).symm ▸ inclusion_lifts (stage M t).hom q hq

private theorem fills : FillsAtSuccessor (diagram M) (augmented M) := by
  intro t x n z hz b hb
  rw [transition_eq]
  exact successor_fills (stage M t).hom x n z hz b hb

/-- A projectively cofibrant right DG module equipped with a pointwise surjective
quasi-isomorphism to the given module. The coefficient ring need not be a field. -/
def projectiveReplacement : ModuleReplacement M :=
  replacementOfTower (diagram M) (augmented M) (first_cofibrant M) (step_lifts M) (fills M)

end MathlibExt.CategoryTheory.DGModuleCells
