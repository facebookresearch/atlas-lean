/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonMode

/-!
# Tests for the modes and moment series of the Poisson law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.Probability.Distributions.PoissonMode

/-- Below the mean `7 / 2`, the mass of `1` is smaller than the mass of `3`. -/
example : (poissonMeasure (7 / 2)).real {1} < (poissonMeasure (7 / 2)).real {3} :=
  strictMonoOn_poissonMeasure_real_singleton (7 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- Above the mean `1 / 2`, the mass of `3` is smaller than the mass of `0`. -/
example : (poissonMeasure (1 / 2)).real {3} < (poissonMeasure (1 / 2)).real {0} :=
  strictAntiOn_poissonMeasure_real_singleton (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The mean `5 / 2` is no natural number, and its unique mode is `2`. -/
example (n : ℕ) (hn : n ≠ 2) :
    (poissonMeasure (5 / 2)).real {n} < (poissonMeasure (5 / 2)).real {2} := by
  have hfloor : ⌊((5 / 2 : ℝ≥0) : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hnat (m : ℕ) : ((5 / 2 : ℝ≥0) : ℝ) ≠ m := by
    intro h
    have h2 : (2 : ℝ) < m := by norm_num at h; linarith
    have h3 : (m : ℝ) < 3 := by norm_num at h; linarith
    have hm2 : 2 < m := by exact_mod_cast h2
    have hm3 : m < 3 := by exact_mod_cast h3
    omega
  have h := poissonMeasure_real_singleton_lt_floor hnat (n := n) (by rw [hfloor]; exact hn)
  rwa [hfloor] at h

/-- The integer mean `3` has the two equal modes `2` and `3`, above the mass of `5`. -/
example : (poissonMeasure 3).real {2} = (poissonMeasure 3).real {3} ∧
    (poissonMeasure 3).real {5} < (poissonMeasure 3).real {3} := by
  have h := poissonMeasure_real_singleton_modes_of_eq_natCast (r := 3) (m := 3) (by norm_num)
    (by norm_num)
  exact ⟨h.1, h.2 5 (by norm_num) (by norm_num)⟩

/-- At mean zero the mean and variance series both sum to zero. -/
example : HasSum (fun n : ℕ ↦ (n : ℝ) * (poissonMeasure 0).real {n}) 0 ∧
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * (poissonMeasure 0).real {n}) 0 := by
  refine ⟨by simpa using hasSum_natCast_mul_poissonMeasure_real_singleton 0, ?_⟩
  simpa using hasSum_sq_sub_mul_poissonMeasure_real_singleton 0

/-- Two copies of the same Poisson count, far from independent, still give `2 p_n` on average. -/
example (r : ℝ≥0) (n : ℕ) :
    ∫ k, (∑ _i : Fin 2, if k = n then (1 : ℝ) else 0) ∂poissonMeasure r =
      2 * (poissonMeasure r).real {n} := by
  have h := integral_sum_ite_eq_of_hasLaw_poissonMeasure (P := poissonMeasure r) (r := r)
    (X := fun (_ : Fin 2) (k : ℕ) ↦ k) (fun _ ↦ HasLaw.id) n
  simpa using h

end MathlibExtTest.Probability.Distributions.PoissonMode
