/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.AntitheticIntegralFeedback
import Mathlib.Tactic.NormNum

/-! # Tracking a species downstream of the actuated species -/

open WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted
open MeasureTheory Filter Topology

noncomputable section

-- Conversion of the first species to the second, then degradation of the second.
private def cascade : OpenLoop 1 2 where
  ζ j i := if i = j then -1 else if j = 0 then 1 else 0
  prop j x := x j
  prop_nonneg _ _ := Nat.cast_nonneg _
  admissible j x h i := by
    have hj : 0 < x j := by exact_mod_cast h
    split
    · subst i
      omega
    · split <;> omega

private abbrev State := (Fin 2 → ℕ) × ℕ × ℕ

private def rates := closedLoopRate cascade 5 2 1 3 1

-- At the boundary, measurement has rate zero but the reference clock still runs.
example : rates (0, 0, 0) (0, 0, 1) = 0 := by
  simp [rates, closedLoopRate, cascade]

example : rates (0, 0, 0) (0, 1, 0) = 5 := by
  simp [rates, closedLoopRate, cascade]

-- The measured coordinate is 1, whereas actuation adds to coordinate 0.
example {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → State}
    {E : ℕ → Ω → ℝ} (he : IsErgodic rates Set.univ) (h : IsJumpHold rates P Y E)
    (hi : ∀ᵐ ω ∂P, Y 0 ω = (0, 0, 0)) (hm : HasBoundedMoments rates P Y E) :
    Tendsto (fun t => ∫ ω, ((stateAt rates Y E ω t).1 1 : ℝ) ∂P) atTop (𝓝 (5 / 2)) :=
  tendsto_expectation_of_isErgodic cascade (μ := 5) (θ := 2) (η := 1) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 he (Set.mem_univ _) h hi hm

end
