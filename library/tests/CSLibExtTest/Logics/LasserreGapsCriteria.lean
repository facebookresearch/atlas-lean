/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.LasserreGapsCriteria

open Cslib.Logic.LasserreGaps

-- With no constraints the unshifted matrix at level one is already enough on one bit.
example (y : Moments 1) (hs : y ∅ = 1) (hp : (momentMatrix 1 y).PosSemidef) :
    0 ≤ y {0} ∧ y {0} ≤ 1 := by
  obtain ⟨w, hw, hs', -, h⟩ := (level_n_minus_one_gap_criteria (by decide : 0 < 1)).1
    0 Fin.elim0 y ⟨hs, hp, fun j ↦ j.elim0⟩
  rw [h]
  constructor
  · refine Finset.sum_nonneg fun J _ ↦ mul_nonneg (hw J) ?_
    unfold vertexMoments
    split <;> simp
  · rw [← hs']
    refine Finset.sum_le_sum fun J _ ↦ mul_le_of_le_one_right (hw J) ?_
    unfold vertexMoments
    split <;> simp

-- The cut -x ≥ 0 is tight at the only feasible point. One violation is not enough for SVC.
example (f : Affine 1) : ¬ LinearGap 0 f (fun _ : Fin 1 ↦ ⟨0, fun _ ↦ -1⟩) := by
  intro h
  have hc := ((level_n_minus_one_gap_criteria (by decide : 0 < 1)).2.1 1 (by decide) f
    (fun _ ↦ ⟨0, fun _ ↦ -1⟩) ⟨∅, by simp [Affine.value]⟩
    (fun _ ↦ ⟨{0}, by norm_num [Affine.value]⟩)).2 h 0
  obtain ⟨K, hk, hrest⟩ := hc
  by_cases he : ∅ = K
  · rw [← he] at hk
    simp [Affine.value] at hk
  · have := hrest ∅ he
    simp [Affine.value] at this

-- At the reciprocal boundary, half the mass on each vertex witnesses a gap for min -x.
example : LinearGap 0 (⟨0, fun _ ↦ -1⟩ : Affine 1) (fun _ : Fin 1 ↦ ⟨1/2, fun _ ↦ -1⟩) := by
  have hall : (Finset.univ : Finset (Vertex 1)) = {∅, {0}} := by decide
  apply (linearGap_iff_weightCriterion (by decide : 0 < 1) (by decide : 0 < 1) _ _
    ⟨∅, by norm_num [Affine.value]⟩ (fun _ ↦ ⟨{0}, by norm_num [Affine.value]⟩)).mpr
  refine ⟨fun _ ↦ 1/2, fun _ ↦ by norm_num, ?_, fun _ ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hall]; norm_num
  · refine ⟨{0}, by norm_num [Affine.value], fun I hi ↦ ?_⟩
    have hI := Finset.mem_univ I
    simp [hall, hi] at hI
    rw [hI]; norm_num [Affine.value]
  · rw [hall]; norm_num [Affine.value]
  · intro I hi
    have hI := Finset.mem_univ I
    rw [hall] at hI
    have := hi 0
    rcases Finset.mem_insert.mp hI with rfl | hI
    · rw [hall]; norm_num [Affine.value]
    · rw [Finset.mem_singleton.mp hI] at this
      norm_num [Affine.value] at this

-- No assumptions on the range are needed for the cost -3 + 7x₀ on two bits.
example : ¬ UnconstrainedGap 1 (fun I : Vertex 2 ↦ if I = ∅ then -3 else if I = {0} then 7 else 0) :=
  fun h ↦ (level_n_minus_one_gap_criteria (by decide : 0 < 2)).2.2 _ h
    (by rw [ite_eq_right (by decide), ite_eq_right (by decide)])

-- The normalized interface retains the same conclusion, with all its original arguments.
example (f : Vertex 2 → ℝ) (h : ∀ J, 0 ≤ cubeValue f J ∧ cubeValue f J ≤ 1)
    (h0 : cubeValue f ∅ = 0) (h1 : cubeValue f {0} = 1) (hf : f Finset.univ = 0) :
    ¬ UnconstrainedGap 1 f :=
  fun hg ↦ fullDegree_of_unconstrainedGap (by decide) f h ⟨_, h0⟩ ⟨_, h1⟩ hg hf
