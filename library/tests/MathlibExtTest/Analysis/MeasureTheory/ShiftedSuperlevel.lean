/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.MeasureTheory.ShiftedSuperlevel

open MeasureTheory OpenProblem30000631
open scoped ENNReal

namespace MathlibExtTest.Analysis.MeasureTheory.ShiftedSuperlevel

private lemma measurableSet_Icc_coord0 :
    @MeasurableSet (NullMeasurableSpace (Fin 1 → ℝ) volume)
      NullMeasurableSpace.instMeasurableSpace
      (Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0 : ℝ) 2)) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).nullMeasurableSet

-- Helper: coordinate projection `x ↦ x 0` is measurable on the completed space.
private lemma measurable_coord0 :
    Measurable (fun x : NullMeasurableSpace (Fin 1 → ℝ) volume => x 0) := by
  intro s hs
  exact ((measurable_pi_apply (0 : Fin 1)) hs).nullMeasurableSet

-- On `[0, 2]` with `f = 2` on `[0, 1)` and `f = 0` on `[1, 2]`, the bound holds for both
-- negative shift `a = -1` (case `a ≤ t / 2`) and large positive shift `a = 1` (case `t / 2 < a`).
example (a : ℝ) (ha : a = -1 ∨ a = 1) :
    let E : Set (NullMeasurableSpace (Fin 1 → ℝ) volume) :=
      Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0 : ℝ) 2)
    let f : E → ℝ≥0∞ := fun x => if x.val 0 < 1 then 2 else 0
    euclideanVolume (Subtype.val '' {x : E | ENNReal.ofReal 1 < f x}) ≤
      euclideanVolume (Subtype.val ''
        {x : E | ENNReal.ofReal (1 / 2) < ((f x : EReal) - a).abs}) := by
  intro E f
  have hE : MeasurableSet E := measurableSet_Icc_coord0
  have hf : Measurable f := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt (measurable_coord0.comp measurable_subtype_coe) measurable_const
  have hvolE : euclideanVolume E = 2 := by
    change (volume : Measure (Fin 1 → ℝ))
      (Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0 : ℝ) 2)) = 2
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  have hZeq : Subtype.val '' {x : E | f x = 0} =
      Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (1 : ℝ) 2) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hfy, rfl⟩
      intro i _
      fin_cases i
      have hy0 := hy 0 (Set.mem_univ 0)
      have hnot : ¬ y 0 < 1 := by
        intro hlt
        change (if y 0 < 1 then (2 : ℝ≥0∞) else 0) = 0 at hfy
        simp [hlt] at hfy
      exact ⟨le_of_not_gt hnot, hy0.2⟩
    · intro hx
      have hx0 : 1 ≤ x 0 ∧ x 0 ≤ 2 := hx 0 (Set.mem_univ 0)
      have hxE : x ∈ E := fun i _ => by
        fin_cases i
        exact ⟨by show (0 : ℝ) ≤ x 0; linarith [hx0.1], hx0.2⟩
      refine ⟨⟨x, hxE⟩, ?_, rfl⟩
      change (if x 0 < 1 then (2 : ℝ≥0∞) else 0) = 0
      simp [not_lt_of_ge hx0.1]
  have hvolZ : euclideanVolume (Subtype.val '' {x : E | f x = 0}) = 1 := by
    refine (congrArg (volume : Measure (Fin 1 → ℝ)) hZeq).trans ?_
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
    norm_num
  have hzero : euclideanVolume E / 2 ≤ euclideanVolume (Subtype.val '' {x : E | f x = 0}) := by
    rw [hvolE, hvolZ, ENNReal.div_self (by norm_num) (by norm_num)]
  rcases ha with rfl | rfl <;>
    exact volume_superlevel_le_volume_shifted_superlevel hE hf hzero _ 1 (by norm_num)

-- On all of `ℝ` with `f = ⊤` on `(-∞, 0)` and `f = 0` on `[0, ∞)`, the bound holds with
-- infinite domain volume and infinite values of `f` for every shift `a : ℝ` (e.g. `0` and `2`).
example (a : ℝ) :
    let E : Set (NullMeasurableSpace (Fin 1 → ℝ) volume) := Set.univ
    let f : E → ℝ≥0∞ := fun x => if x.val 0 < 0 then ⊤ else 0
    euclideanVolume (Subtype.val '' {x : E | ENNReal.ofReal 1 < f x}) ≤
      euclideanVolume (Subtype.val ''
        {x : E | ENNReal.ofReal (1 / 2) < ((f x : EReal) - a).abs}) := by
  intro E f
  have hE : MeasurableSet E := MeasurableSet.univ
  have hf : Measurable f := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt (measurable_coord0.comp measurable_subtype_coe) measurable_const
  have hZeq : Subtype.val '' {x : E | f x = 0} =
      Set.pi Set.univ (fun _ : Fin 1 => Set.Ici (0 : ℝ)) := by
    ext x
    constructor
    · rintro ⟨⟨y, _⟩, hfy, rfl⟩
      intro i _
      fin_cases i
      have hnot : ¬ y 0 < 0 := by
        intro hlt
        change (if y 0 < 0 then (⊤ : ℝ≥0∞) else 0) = 0 at hfy
        simp [hlt] at hfy
      exact le_of_not_gt hnot
    · intro hx
      refine ⟨⟨x, Set.mem_univ x⟩, ?_, rfl⟩
      have hx0 : 0 ≤ x 0 := hx 0 (Set.mem_univ 0)
      change (if x 0 < 0 then (⊤ : ℝ≥0∞) else 0) = 0
      simp [not_lt_of_ge hx0]
  have hvolZ : euclideanVolume (Subtype.val '' {x : E | f x = 0}) = ⊤ := by
    refine (congrArg (volume : Measure (Fin 1 → ℝ)) hZeq).trans ?_
    rw [volume_pi_pi]
    simp [Real.volume_Ici]
  have hzero : euclideanVolume E / 2 ≤ euclideanVolume (Subtype.val '' {x : E | f x = 0}) := by
    rw [hvolZ]
    exact le_top
  exact volume_superlevel_le_volume_shifted_superlevel hE hf hzero a 1 (by norm_num)

end MathlibExtTest.Analysis.MeasureTheory.ShiftedSuperlevel
