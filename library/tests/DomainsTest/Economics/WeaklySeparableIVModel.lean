/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.WeaklySeparableIVModel

/-!
# Checks for the normalized binary treatment model

A uniform rank, constant covariates, universal treatment, and constant potential outcomes
zero and one. These examples include the upper endpoint of the rank interval.
-/

open MeasureTheory ProbabilityTheory Set Domains.Economics

namespace DomainsTest.Economics

private lemma ivSelectionLaw {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (P : Measure ℝ) [IsProbabilityMeasure P] (x : E) :
    condDistrib id (fun _ : ℝ ↦ x) P x = P := by
  have h : P.map (fun _ ↦ x) {x} = 1 := by
    rw [Measure.map_apply measurable_const (measurableSet_singleton x)]
    simp
  ext s hs
  rw [condDistrib_apply_of_ne_zero measurable_const measurable_id x (by rw [h]; exact one_ne_zero),
    h, Measure.map_apply (measurable_const.prodMk measurable_id) ((measurableSet_singleton x).prod hs)]
  simp

example : ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (M : WeaklySeparableIVModel P 0 1),
    M.mtrTarget (Measure.dirac 1) (fun d _ _ ↦ if d then 1 else -1) = 1 ∧
    M.mtrTarget volume (fun d _ _ ↦ if d then 1 else -1) = 1 ∧
    ∃ s : M.IVLikeSpec, M.ivLikeEstimand s = 1 := by
  let P : Measure ℝ := volume.restrict (Icc 0 1)
  let : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  let z : (Fin 0 → ℝ) × (Fin 1 → ℝ) := 0
  let y := fun d : Bool ↦ if d then (1 : ℝ) else 0
  let M : WeaklySeparableIVModel P 0 1 := {
    Z := fun _ ↦ z
    D := fun _ ↦ true
    Y := fun _ ↦ 1
    Yp := fun d _ ↦ y d
    U := id
    ν := fun _ ↦ 1
    m := fun d _ ↦ y d
    measurable_Z := measurable_const
    measurable_D := measurable_const
    measurable_Y := measurable_const
    measurable_Yp := fun _ ↦ measurable_const
    measurable_U := measurable_id
    measurable_ν := measurable_const
    measurable_m := fun _ ↦ measurable_const
    threshold := fun _ ↦ ⟨zero_le_one, le_rfl⟩
    selection := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with u hu
      exact ⟨fun _ ↦ hu.2, fun _ ↦ rfl⟩
    observed := Filter.Eventually.of_forall fun _ ↦ rfl
    independent := Filter.Eventually.of_forall fun _ ↦
      (ivSelectionLaw P z).trans (ivSelectionLaw P z.1).symm
    square := fun _ ↦ memLp_const _
    mean := by
      intro d
      rw [condExp_const (measurable_id.prodMk (measurable_const (a := z))).comap_le,
        condExp_const (measurable_id.prodMk (measurable_const (a := z.1))).comap_le]
    continuous := by
      refine Filter.Eventually.of_forall fun _ ↦ ?_
      change NullSingletonClass (condDistrib id (fun _ ↦ z.1) P z.1)
      rw [ivSelectionLaw]
      unfold P
      infer_instance
    uniform := Filter.Eventually.of_forall fun _ ↦ ivSelectionLaw P z
    mtr := by
      intro d
      rw [condExp_const (measurable_id.prodMk (measurable_const (a := z.1))).comap_le] }
  refine ⟨P, inferInstance, M, ?_, ?_, ?_⟩
  · rw [M.mtrTarget_dirac 1 ⟨zero_le_one, le_rfl⟩ (fun _ ↦ integrable_const _)]
    simp [M, y]
  · rw [M.mtrTarget_volume]
    simp [M, y]
  · refine ⟨⟨fun _ ↦ 1, measurable_const, memLp_const _⟩, ?_⟩
    simp [WeaklySeparableIVModel.ivLikeEstimand, M]

end DomainsTest.Economics
