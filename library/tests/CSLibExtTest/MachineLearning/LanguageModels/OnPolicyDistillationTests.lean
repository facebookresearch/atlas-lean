/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.OnPolicyDistillation
import Mathlib.Tactic.NormNum

/-!
# Tests for distillation into a student with independent tokens

* For the teacher with two answers of $20$ tokens, the off-policy student writes an answer of the
  teacher with probability $2/2^{20} = 2^{-19}$, below $2 \cdot 10^{-6}$.
* For $3$ tokens, the student that writes all true has reverse divergence $\log 2$ from the teacher
  with two answers, and the student with independent uniform tokens has reverse divergence
  $\infty$.
* For $3$ tokens, the student that writes all true has forward divergence $\infty$ from the teacher
  with two answers, while the off-policy student has forward divergence $2 \log 2$.

Every hypothesis of the theorems is proved for these examples.
-/

open MeasureTheory InformationTheory Cslib.MachineLearning.Distillation

example : (Measure.pi fun t : Fin 20 => ((twoModeTeacher 20).map fun y => y t).toMeasure).real
    {fun _ => true, fun _ => false} = 2 / 2 ^ 20 ∧ (2 : ℝ) / 2 ^ 20 < 2 * 10 ^ (-6 : ℤ) := by
  refine ⟨(forward_student_twoModeTeacher (by norm_num)).2.1, by norm_num⟩

example : klDiv (Measure.pi fun _ : Fin 3 => (PMF.pure true).toMeasure)
    (twoModeTeacher 3).toMeasure = ENNReal.ofReal (Real.log 2) :=
  (reverse_divergence_twoModeTeacher (by norm_num) _).1 (Or.inl fun _ => rfl)

example : klDiv (Measure.pi fun t : Fin 3 => ((twoModeTeacher 3).map fun y => y t).toMeasure)
    (twoModeTeacher 3).toMeasure = ⊤ := by
  refine (reverse_divergence_twoModeTeacher (by norm_num) _).2 ?_
  rintro (h | h)
  · have := congrArg (fun p : PMF Bool => p false) (h 0)
    simp only [(forward_student_twoModeTeacher (by norm_num : 1 ≤ 3)).1] at this
    simp at this
  · have := congrArg (fun p : PMF Bool => p true) (h 0)
    simp only [(forward_student_twoModeTeacher (by norm_num : 1 ≤ 3)).1] at this
    simp at this

example : klDiv (twoModeTeacher 3).toMeasure (Measure.pi fun _ : Fin 3 => (PMF.pure true).toMeasure)
    = ⊤ ∧ klDiv (twoModeTeacher 3).toMeasure
      (Measure.pi fun t : Fin 3 => ((twoModeTeacher 3).map fun y => y t).toMeasure) =
      ENNReal.ofReal (2 * Real.log 2) := by
  refine ⟨?_, ?_⟩
  · rw [forward_divergence_eq, ENNReal.add_eq_top]
    right
    rw [ENNReal.sum_eq_top]
    refine ⟨0, Finset.mem_univ _, klDiv_of_not_ac fun hac => ?_⟩
    have h1 : (PMF.pure true).toMeasure {false} = 0 := by simp
    have h2 := hac h1
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      (forward_student_twoModeTeacher (by norm_num : 1 ≤ 3)).1] at h2
    simp at h2
  · rw [(forward_student_twoModeTeacher (by norm_num : 1 ≤ 3)).2.2]
    norm_num
