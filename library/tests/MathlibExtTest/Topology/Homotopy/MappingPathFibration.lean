/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.MappingPathFibration

/-!
# Tests for the mapping path fibration
-/

open CategoryTheory Limits ContinuousMap TopCat Set
open scoped MonoidalCategory

namespace MathlibExtTest.MappingPathFibration

-- The original path is curved even though both its endpoints equal w. After lifting, its
-- initial midpoint is unchanged and the two endpoints have moved in opposite directions.
example : ∃ L : C(ℝ × unitInterval, C(unitInterval, ℝ)),
    (∀ w, L (w, 0) ⟨1 / 2, by constructor <;> norm_num⟩ = w + 1 / 4) ∧
    (∀ w t, L (w, t) 0 = w - (t : ℝ)) ∧ ∀ w t, L (w, t) 1 = w + (t : ℝ) := by
  let F : C(ℝ × unitInterval, ℝ) := ⟨fun z ↦ z.1 + z.2 * (1 - (z.2 : ℝ)), by fun_prop⟩
  let l : C(ℝ × unitInterval, ℝ) := ⟨fun z ↦ z.1 - (z.2 : ℝ), by fun_prop⟩
  let r : C(ℝ × unitInterval, ℝ) := ⟨fun z ↦ z.1 + (z.2 : ℝ), by fun_prop⟩
  obtain ⟨L, h₀, hl, hr⟩ := exists_pathEndpointLift F.curry l r (by simp [l, F]) (by simp [r, F])
  refine ⟨L, fun w ↦ ?_, hl, hr⟩
  rw [h₀]; change w + (1 / 2 : ℝ) * (1 - 1 / 2) = w + 1 / 4; ring

private abbrev U := TopCat.of Unit
private abbrev J := TopCat.of unitInterval
private abbrev zeroMap : U ⟶ J := TopCat.const 0

-- The point inclusion at zero does not lift the track from zero to one. With the same
-- target, its mapping path replacement has the homotopy lifting property for every space.
example : ¬ HasLiftingProperty (ι₀ (X := U)) zeroMap ∧
    ∀ W : TopCat.{0}, HasLiftingProperty (ι₀ (X := W)) (homotopyPullbackRight zeroMap (𝟙 J)) := by
  refine ⟨?_, mappingPathProjection_hasLiftingProperty zeroMap⟩
  intro h
  let b : U ⊗ TopCat.I ⟶ J := TopCat.ofHom (⟨fun z ↦ TopCat.I.homeomorph z.2,
    TopCat.I.homeomorph.continuous.comp continuous_snd⟩ : C((U ⊗ TopCat.I : TopCat), unitInterval))
  have sq : CommSq (𝟙 U) ι₀ zeroMap b := ⟨rfl⟩
  exact zero_ne_one (show (0 : unitInterval) = 1 from
    ConcreteCategory.congr_hom sq.fac_right ((), 1))

-- The original homotopy fiber is the strict pullback of the endpoint fibration at b.
-- The comparison retains both the original source point and its stored path.
example {A B : TopCat.{0}} (f : A ⟶ B) (b : B) :
    let g : TopCat.of PUnit.{1} ⟶ B := TopCat.const b
    ∃ e : homotopyFiber f b ≅ pullback (homotopyPullbackRight f (𝟙 B)) g,
      (e.hom ≫ pullback.fst _ _ ≫ homotopyPullbackLeft f (𝟙 B) = homotopyFiberToTotal f b) ∧
      (e.hom ≫ pullback.fst _ _ ≫ homotopyPullbackPath f (𝟙 B) = homotopyFiberPath f b) := by
  intro g; let h := isPullback_mappingPathProjection f g
  refine ⟨h.isoPullback, ?_, ?_⟩
  · rw [← Category.assoc, h.isoPullback_hom_fst]; simp [homotopyPullbackToMappingPath, g]
  · rw [← Category.assoc, h.isoPullback_hom_fst]; simp [homotopyPullbackToMappingPath, g]

end MathlibExtTest.MappingPathFibration
