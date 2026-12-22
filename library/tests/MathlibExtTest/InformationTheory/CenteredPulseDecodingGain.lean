/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CenteredPulseDecodingGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open MeasureTheory Set
open scoped BigOperators

example (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] :
    let win := fun C : Fin 2 → Fin 2 → ℝ =>
      {z : Fin 2 → ℝ | ∀ j, j ≠ 0 →
        (∑ i, z i ^ 2) < ∑ i, (C 0 i + z i - C j i) ^ 2}
    μ.real (win (fun m i => if i = m then Real.sqrt 2 else 0)) <
      μ.real (win (fun m i => if i = m then 1 else -1)) := by
  classical
  let win := fun C : Fin 2 → Fin 2 → ℝ =>
    {z : Fin 2 → ℝ | ∀ j, j ≠ 0 →
      (∑ i, z i ^ 2) < ∑ i, (C 0 i + z i - C j i) ^ 2}
  let t : ℝ := Real.sqrt 2 * Real.sqrt ((2 : ℝ) / (2 - 1))
  have ht : t = 2 := by
    change Real.sqrt 2 * Real.sqrt ((2 : ℝ) / (2 - 1)) = 2
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num]
    exact Real.mul_self_sqrt (by norm_num)
  have h := (InformationTheory.centered_pulse_decoding_gain 0 (Real.sqrt 2)
    (by positivity) 0).2.2.2.2 μ
  change μ.real (win (fun m i => (if i = m then Real.sqrt 2 else 0) - 0)) <
    μ.real (win (fun m i => (if i = m then t else 0) - t / 2)) at h
  rw [ht] at h
  have hb : (fun m i : Fin 2 => (if i = m then (2 : ℝ) else 0) - 2 / 2) =
      fun m i : Fin 2 => if i = m then (1 : ℝ) else -1 := by
    funext m i
    by_cases hi : i = m <;> norm_num [hi]
  rw [hb] at h
  simpa only [sub_zero] using h
