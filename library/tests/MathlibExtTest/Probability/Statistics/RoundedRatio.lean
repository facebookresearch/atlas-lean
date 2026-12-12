/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.RoundedRatio

/-! # Rounding at the boundary of the half-unit window, and consistency despite a bad first draw -/

@[expose] public section

open MeasureTheory Filter Topology

namespace MathlibExtTest.Probability.Statistics.RoundedRatio

-- At the upper boundary of the half-unit window, rounding does not recover two.
example : round ((5 : ℝ) / 2) ≠ 2 := by
  rw [ne_eq, round_eq_iff, Set.mem_Ico]
  norm_num

-- A bad first observation does not prevent consistency. Subsequent depths grow with coverage.
example (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let D := fun m : ℕ => (m : ℝ) + 1
    let d := fun (m : ℕ) (b : Bool) => if m = 0 ∧ b = true then 0 else 2 * D m
    Tendsto (fun m => μ.real {b | round (d m b / D m) = 2}) atTop (𝓝 1) := by
  intro D d
  have hD (m : ℕ) : 0 < D m := by dsimp [D]; positivity
  apply (roundedRatio_consistent μ 2 D hD d (fun m _ => D m) (fun _ => .of_discrete)
    (fun _ => measurable_const) ?_ ?_).2
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
    have hm0 : m ≠ 0 := by omega
    simp [d, hm0, (hD m).ne', hε.not_ge]
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simp [div_self (hD _).ne', hε.not_ge]

end MathlibExtTest.Probability.Statistics.RoundedRatio
