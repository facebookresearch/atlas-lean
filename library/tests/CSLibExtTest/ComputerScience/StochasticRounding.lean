/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.StochasticRounding

/-!
# Tests for proportional stochastic rounding

Unequal endpoint probabilities, exact representable inputs, independent seeds, floating-point
bounds in both formats, the subnormal counterexample and the midpoint criterion.
-/

namespace CSLibExtTest.ComputerScience.StochasticRounding

open MeasureTheory ProbabilityTheory
open Cslib.Algorithms.Lean.FloatingPoint
open Cslib.Algorithms.Lean.FloatingPoint.StochasticRounding

private theorem unit_pair (x : ℝ) (hx₀ : 0 < x) (hx₁ : x < 1) :
    IsRoundingPair {0, 1} x 0 1 := by
  constructor
  · refine ⟨⟨by simp, hx₀.le⟩, ?_⟩
    rintro r ⟨hr, hle⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact le_rfl
    · change 1 ≤ x at hle
      linarith
  · refine ⟨⟨by simp, hx₁.le⟩, ?_⟩
    rintro r ⟨hr, hle⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · change x ≤ 0 at hle
      linarith
    · exact le_rfl

example :
    (law (1 / 4) 0 1).real {1} = 1 / 4 ∧
    (law (1 / 4) 0 1).real {0} = 3 / 4 ∧
    (∫ r, r ∂law (1 / 4) 0 1) = 1 / 4 ∧
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (round (1 / 4) 0 1) = law (1 / 4) 0 1 ∧
    (∀ᵐ r ∂law (1 / 4) 0 1, r ∈ ({0, 1} : Set ℝ) ∧ (r = 0 ∨ r = 1)) := by
  have h := stochastic_rounding_specification.1 {0, 1} (1 / 4) 0 1
    (unit_pair _ (by norm_num) (by norm_num))
  have hm := h.2.2.2.2.1 (by norm_num)
  norm_num at hm
  exact ⟨hm.1, hm.2, h.2.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

example : law 1 1 1 = Measure.dirac (1 : ℝ) := by
  have hpair : IsRoundingPair {0, 1} 1 1 1 := by
    constructor
    · exact ⟨⟨by simp, le_rfl⟩, fun _ h => h.2⟩
    · exact ⟨⟨by simp, le_rfl⟩, fun _ h => h.2⟩
  exact (stochastic_rounding_specification.1 {0, 1} 1 1 1 hpair).2.2.2.2.2.1 (by simp)

example : IsProbabilityMeasure (seeds 3) ∧
    iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) => ω i) (seeds 3) ∧
    (seeds 3).map (fun ω => ω (1 : Fin 3)) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have h := stochastic_rounding_specification.2.1 3
  exact ⟨h.1, h.2.1, h.2.2 1⟩

example :
    (∃ δ : ℝ, fl 2 (9 / 8 : ℝ) = (9 / 8 : ℝ) * (1 + δ) ∧ |δ| ≤ 1 / 4) ∧
    ∃ lower upper : ℝ,
      IsRoundingPair {r : ℝ | IsFloat 2 r} (9 / 8) lower upper ∧
      ∀ r : ℝ, r = lower ∨ r = upper →
        ∃ δ : ℝ, r = (9 / 8 : ℝ) * (1 + δ) ∧ |δ| ≤ 1 / 2 := by
  have h := stochastic_rounding_specification.2.2.1 2 (by norm_num) (9 / 8)
  norm_num at h ⊢
  exact h

example : ∃ lower upper : ℝ,
    IsRoundingPair {r : ℝ | IsFloatIn 3 (-2) 2 r} (-9 / 8) lower upper ∧
    ∀ r : ℝ, r = lower ∨ r = upper →
      ∃ δ : ℝ, r = (-9 / 8 : ℝ) * (1 + δ) ∧ |δ| ≤ 1 / 4 := by
  have h := stochastic_rounding_specification.2.2.2.1 3 (by norm_num) (-2) 2
    (by norm_num) (-9 / 8) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

example :
    IsLeast {r : ℝ | IsFloatIn 3 (-2) 2 r ∧ 0 < r} (1 / 4) ∧
    IsRoundingPair {r : ℝ | IsFloatIn 3 (-2) 2 r} (1 / 8) 0 (1 / 4) ∧
    (law (1 / 8) 0 (1 / 4)).real {0} = 1 / 2 ∧
    (law (1 / 8) 0 (1 / 4)).real {1 / 4} = 1 / 2 ∧
    (∀ r : ℝ, r = 0 ∨ r = 1 / 4 →
      ∃ δ : ℝ, r = (1 / 8) * (1 + δ) ∧ |δ| = 1) ∧
    (2 : ℝ) * 2 ^ (-3 : ℤ) < 1 := by
  have h := stochastic_rounding_specification.2.2.2.2.1 3 (by norm_num) (-2) 2 (by norm_num)
  norm_num at h ⊢
  exact h

example :
    (∫ r : ℝ, r ∂bernoulliMeasure 1 0 ⟨(1 : ℝ) / 2, by norm_num⟩) ≠ 1 / 4 := by
  have h := stochastic_rounding_specification.2.2.2.2.2 {0, 1} (1 / 4) 0 1
    (unit_pair _ (by norm_num) (by norm_num)) (by norm_num)
  norm_num at h ⊢
  exact h

example :
    (∫ r : ℝ, r ∂bernoulliMeasure 1 0 ⟨(1 : ℝ) / 2, by norm_num⟩) = 1 / 2 := by
  exact (stochastic_rounding_specification.2.2.2.2.2 {0, 1} (1 / 2) 0 1
    (unit_pair _ (by norm_num) (by norm_num)) (by norm_num)).mpr (by norm_num)

end CSLibExtTest.ComputerScience.StochasticRounding
