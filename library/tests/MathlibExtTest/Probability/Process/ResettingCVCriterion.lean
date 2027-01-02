/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ResettingCVCriterion
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-!
# Tests for the coefficient-of-variation criterion
-/

open Real Set Filter MeasureTheory ProbabilityTheory.ResettingCV
open scoped Topology

-- A deterministic completion time `T = 2`: mean `2`, second moment `4`, `CV² = 0`.
example : cv2 (Measure.dirac ()) (fun _ : Unit => (2 : ℝ)) = 0 := by
  simp [cv2]

-- For `r > 0`, its mean under resetting is `(1 − e^{−2r}) / (r e^{−2r})`.
example (r : ℝ) : meanReset (Measure.dirac ()) (fun _ : Unit => (2 : ℝ)) r =
    (1 - exp (-(r * 2))) / (r * exp (-(r * 2))) := by
  simp [meanReset, laplace, ProbabilityTheory.mgf, neg_mul]

-- With `CV² = 0 < 1`, small resetting rates slow the deterministic time down.
example : ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
    ∫ _ω, (2 : ℝ) ∂(Measure.dirac ()) < meanReset (Measure.dirac ()) (fun _ : Unit => (2 : ℝ)) r :=
  exists_slowdown aemeasurable_const (Eventually.of_forall fun _ => by norm_num)
    (integrable_const _) (by simp) (by simp [cv2])

-- The slope at `r = 0⁺` is `E[T]²/2 · (1 − CV²) = 2`.
example : Tendsto (fun r => (meanReset (Measure.dirac ()) (fun _ : Unit => (2 : ℝ)) r -
    ∫ _ω, (2 : ℝ) ∂(Measure.dirac ())) / r) (𝓝[>] 0) (𝓝 2) := by
  have h := tendsto_slope_cv2 (P := Measure.dirac ()) (T := fun _ : Unit => (2 : ℝ))
    aemeasurable_const (Eventually.of_forall fun _ => by norm_num) (integrable_const _) (by simp)
  have e : (∫ _ω, (2 : ℝ) ∂(Measure.dirac ())) ^ 2 / 2 *
      (1 - cv2 (Measure.dirac ()) (fun _ : Unit => (2 : ℝ))) = 2 := by
    simp [cv2]; norm_num
  rwa [e] at h

-- A four-point law: `T = 4` with probability `1/4`, else `0`. Mean `1`, second moment `4`,
-- `CV² = 3 > 1`, so small resetting rates speed it up.
private noncomputable def P4 : Measure (Fin 4) := (4 : ENNReal)⁻¹ • Measure.count

private instance : IsProbabilityMeasure P4 :=
  ⟨by simp [P4, Measure.count_univ, ENNReal.inv_mul_cancel]⟩

private def T4 (i : Fin 4) : ℝ := if i = 0 then 4 else 0

private theorem P4_int (f : Fin 4 → ℝ) : ∫ i, f i ∂P4 = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [P4, integral_smul_measure, integral_count]
  simp [Fin.sum_univ_four]
  ring

example : ∫ i, T4 i ∂P4 = 1 := by rw [P4_int]; norm_num [T4]

example : cv2 P4 T4 = 3 := by
  unfold cv2; rw [P4_int, P4_int]; norm_num [T4]

example : ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, meanReset P4 T4 r < ∫ i, T4 i ∂P4 := by
  refine exists_speedup Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun i => by unfold T4; split_ifs <;> norm_num) Integrable.of_finite
    ?_ ?_
  · rw [P4_int]; norm_num [T4]
  · unfold cv2; rw [P4_int, P4_int]; norm_num [T4]
