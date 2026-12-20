/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Continuous.StrongResolution

/-!
# Tests for relative injectivity and strong resolutions
-/

namespace BanachGModuleTest

open BanachGModule

variable {G : Type*} [Group G] [TopologicalSpace G] (V : BanachGModule G)

-- Admissibility does not require injectivity.
example : IsAdmissible (0 : ContIntertwiningMap V.ρ V.ρ) :=
  ⟨⟨0, by simp, fun _ => rfl⟩⟩

example : IsAdmissible (ContIntertwiningMap.id : ContIntertwiningMap V.ρ V.ρ) :=
  (isAdmissible_iff_exists_leftInverse (fun _ _ h => h)).2
    ⟨ContinuousLinearMap.id ℝ _, ContinuousLinearMap.norm_id_le, fun _ => rfl⟩

example (h : V.IsContinuous) : V.continuousVectors = ⊤ := by
  ext x
  simp [V.isContinuous_iff_continuous_orbit.mp h x]

example [Subsingleton V.space] : V.IsRelativelyInjective where
  exists_extension _ _ _ _ _ _ := by
    refine ⟨0, ?_, ?_⟩
    · ext x
      exact Subsingleton.elim _ _
    · rw [ContIntertwiningMap.toContinuousLinearMap_zero, norm_zero]
      exact norm_nonneg _

-- The augmentation cannot be zero on a nontrivial module.
example [Nontrivial V.space] :
    ¬ IsStrongResolution (V := fun _ => V) (fun _ => 0) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V.space
  apply hxy
  apply h.resolution.injective
  rfl

private theorem alternating (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsAdmissibleResolution (X := fun _ => E)
      (fun n => if n % 2 = 0 then ContinuousLinearMap.id ℝ E else 0) := by
  refine ⟨⟨fun _ _ h => h, ?_⟩, ⟨fun _ => ContinuousLinearMap.id ℝ E,
    fun _ => ContinuousLinearMap.norm_id_le, fun _ => rfl, ?_⟩⟩
  all_goals
    intro n x
    by_cases hn : n % 2 = 0
    · have hs : (n + 1) % 2 ≠ 0 := by omega
      simp [hn, hs]
    · have hs : (n + 1) % 2 = 0 := by omega
      simp [hn, hs]

-- Alternating identity and zero gives a strong resolution even without joint continuity.
example (h : V.IsRelativelyInjective) :
    IsRelativelyInjectiveStrongResolution (V := fun _ => V)
      (fun n => if n % 2 = 0 then .id else 0) := by
  refine ⟨⟨?_, ?_⟩, fun _ => h⟩
  · simpa only [apply_ite, ContIntertwiningMap.toContinuousLinearMap_id,
      ContIntertwiningMap.toContinuousLinearMap_zero] using (alternating V.space).resolution
  · have hid : mapContinuousVectors (ContIntertwiningMap.id : ContIntertwiningMap V.ρ V.ρ) =
        ContinuousLinearMap.id ℝ V.continuousVectors := by
      ext x
      simp [ContIntertwiningMap.id_apply]
    have hz : mapContinuousVectors (0 : ContIntertwiningMap V.ρ V.ρ) = 0 := by
      ext x
      simp [ContIntertwiningMap.zero_apply]
    simpa only [apply_ite, hid, hz] using alternating V.continuousVectors

end BanachGModuleTest
