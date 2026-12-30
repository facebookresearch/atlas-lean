/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ReplacementIndex
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.DGFibrationCriterion

/-! # The index projection to `Q` is a trivial fibration and splits strictly if `Q` is cofibrant -/

public noncomputable section

open CategoryTheory MathlibExt.DGSource CochainComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

namespace MathlibExt.CategoryTheory.DGReplacementIndex

universe u
variable {k : Type u} [CommRing k] {Q C : DGCat k}
    (F : EnrichedFunctor (Cochains k) Q (RightModule k C))
    (R : ∀ x : Q, ModuleReplacement (F.obj x))

/-- Projection retains the first coordinate in every degree. -/
theorem projection_dgMap {x y : Index F R} (n : ℤ) (a : (hom F R x y).X n) :
    (projection F R).dgMap n (X := x) (Y := y) a = a.1.1 := by
  unfold projection
  generalize_proofs
  apply EnrichedFunctor.dgMap_ofDGMap <;> assumption

/-- The functor to cofibrant modules retains the second coordinate in every degree. -/
theorem models_dgMap {x y : Index F R} (n : ℤ) (a : (hom F R x y).X n) :
    (models F R).dgMap n (X := x) (Y := y) a = a.1.2 := by
  unfold models
  generalize_proofs
  apply EnrichedFunctor.dgMap_ofDGMap <;> assumption

/-- The Hom map of the projection is the degreewise first projection. -/
theorem projection_map (x y : Index F R) :
    (projection F R).map x y = (CompatiblePair.fst _ _ : hom F R x y ⟶ _) := by
  ext1 n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact ((projection F R).dgMap_apply a).symm.trans (projection_dgMap F R n a)

/-- Projection from the DG category of chosen replacements is a trivial fibration. -/
theorem projection_trivial : IsTrivialFibration (projection F R) := by
  have hhom (x y : Index F R) : (∀ n, Function.Surjective (((projection F R).map x y).f n)) ∧
      QuasiIso ((projection F R).map x y) := by
    rw [projection_map]
    obtain ⟨hs, hq⟩ := homPostcompose_trivial (R x.obj).cofibrant (R y.obj).augmentation
      (R y.obj).trivialFibration
    exact CompatiblePair.fst_trivial _ _ hq hs
  apply isTrivialFibration_of_surjective
  · exact fun y ↦ ⟨⟨y⟩, rfl⟩
  · apply (EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap _).2
    intro x y n
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((hhom x y).2.quasiIsoAt n)
  · exact fun x y ↦ (hhom x y).1

/-- A cofibrant source admits a strict section of the projection. -/
theorem exists_section (hQ : IsCofibrant Q) :
    ∃ s : Q ⟶ category F R, s ≫ projection F R = 𝟙 Q :=
  hQ _ _ (projection F R) (projection_trivial F R) (𝟙 Q)

end MathlibExt.CategoryTheory.DGReplacementIndex
