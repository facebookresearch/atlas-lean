/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianStoppedLikelihood
import MathlibExt.Probability.Process.Girsanov
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Tactic

/-! # A data-dependent drift comparison and two Brownian line-crossing probabilities -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal ProbabilityTheory Classical

namespace MathlibExtTest.Probability.BrownianStoppedLikelihood

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private abbrev F (hm : ∀ t, Measurable (B t)) :=
  Filtration.natural B fun i ↦ (hm i).stronglyMeasurable
private def early (B : ℝ≥0 → Ω → ℝ) := {ω | 0 < B 1 ω}
private noncomputable def stop (B : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  (early B).piecewise (fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) fun _ ↦ ((2 : ℝ≥0) : WithTop ℝ≥0)
private lemma stopping (hm : ∀ t, Measurable (B t)) : IsStoppingTime (F hm) (stop B) := by
  apply isStoppingTime_piecewise_const (show (1 : ℝ≥0) ≤ 2 by norm_num)
  exact measurableSet_lt measurable_const
    ((Filtration.stronglyAdapted_natural (fun i ↦ (hm i).stronglyMeasurable) 1).measurable)

-- A positive observation at time one ends the experiment. The likelihood ratio for drifts
-- one and zero uses that observation on the early branch, even though both tilts use B₂.
example (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) :
    let Q (c : ℝ) := (P.withDensity (fun ω ↦ ENNReal.ofReal (brownianLikelihood B c 2 ω))).trim
      (stopping hm).measurableSpace_le
    (Q 1).rnDeriv (Q 0) =ᵐ[Q 0] fun ω ↦ if 0 < B 1 ω then ENNReal.ofReal (exp (B 1 ω - 1 / 2))
      else ENNReal.ofReal (exp (B 2 ω - 1)) := by
  intro Q
  have hb (ω : Ω) : stop B ω ≤ ((2 : ℝ≥0) : WithTop ℝ≥0) := by
    by_cases he : ω ∈ early B <;> simp [stop, he]
  have he := (hB.stopped_drift_likelihood hm hc (stopping hm) hb 0 1).2.2.2
  refine he.trans (ae_of_all _ fun ω ↦ ?_)
  by_cases hw : ω ∈ early B
  · have hv : 0 < B 1 ω := hw
    simp [stoppedValue, stop, hw, hv]
  · have hv : ¬ 0 < B 1 ω := hw
    norm_num [stoppedValue, stop, hw, hv]
    change ENNReal.ofReal (exp (B 2 ω - (2 : ℝ) / 2)) = _; norm_num

-- Neither the intercept nor the slope separately determines the infinite-horizon probability.
example (hB : IsBrownianReal B P) :
    P.real {ω | ∃ t : ℝ≥0, B t ω = 2 + (1 / 2 : ℝ) * t} =
      P.real {ω | ∃ t : ℝ≥0, B t ω = 1 / 2 + (2 : ℝ) * t} ∧
    P.real {ω | ∃ t : ℝ≥0, B t ω = 2 + (1 / 2 : ℝ) * t} < 1 := by
  rw [hB.measure_hits_line (a := 2) (b := 1 / 2) (by norm_num) (by norm_num),
    hB.measure_hits_line (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)]
  norm_num

-- The full, untrimmed terminal tilt and P induce the same centered path law up to T,
-- on the cylinder sigma algebra. This uses main's Cameron--Martin theorem.
example (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (c : ℝ) (T : ℝ≥0) :
    let Q := P.withDensity fun ω ↦ ENNReal.ofReal (brownianLikelihood B c T ω)
    IdentDistrib (fun ω (s : Set.Iic T) ↦ B s ω - c * (s.val : ℝ))
      (fun ω (s : Set.Iic T) ↦ B s ω) Q P := by
  classical
  intro Q
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X (s : Set.Iic T) (ω : Ω) := B s ω - c * (s.val : ℝ)
  let Y (s : Set.Iic T) (ω : Ω) := B s ω
  have hX : AEMeasurable (fun ω ↦ (X · ω)) Q :=
    (show Measurable (fun ω ↦ (X · ω)) from
      .of_eval fun i ↦ (hm i.val).sub measurable_const).aemeasurable
  have hY : AEMeasurable (fun ω ↦ (Y · ω)) P :=
    (show Measurable (fun ω ↦ (Y · ω)) from .of_eval fun i ↦ hm i.val).aemeasurable
  have eq (I : Finset (Set.Iic T)) : Q.map (fun ω ↦ I.restrict (X · ω)) =
      P.map (fun ω ↦ I.restrict (Y · ω)) := by
    let J := I.image Subtype.val
    have hj : ∀ t ∈ J, t ≤ T := by
      intro t ht; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht; exact i.2
    let pick (z : J → ℝ) (i : I) := z ⟨i.val.val, Finset.mem_image_of_mem _ i.2⟩
    have h := MathlibExt.Probability.GirsanovWanted.IsBrownianReal.hasLaw_sub_drift_withDensity
      hB c T J hj
    have hp : Measurable pick := .of_eval fun _ ↦ measurable_pi_apply _
    exact ((h.identDistrib (hB.hasLaw J)).comp hp).map_eq
  refine ⟨hX, hY, ?_⟩
  have h := isProjectiveLimit_map (X := X) hX
  simp_rw [eq] at h
  exact h.unique (isProjectiveLimit_map hY)

end MathlibExtTest.Probability.BrownianStoppedLikelihood
