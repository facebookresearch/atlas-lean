/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.UnderReportedPoissonAutoregression
import Mathlib.Tactic.NormNum

/-! # Regressions for the naive Poisson autoregression under binomial under-reporting -/

set_option autoImplicit false

namespace Domains.Biology.Epidemiology.UnderReportedPoissonAutoregression.Tests

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.Statistics.SampleCorrelation (sampleMean)
open scoped NNReal unitInterval

/-! ### The estimators on short series -/

/-- The series `0, 2, 0, 2` has mean `1`, lag-one autocorrelation
`((-1)(1) + (1)(-1) + (-1)(1)) / 4 = -3/4` and naive endemic estimate `1 · (1 + 3/4)`. -/
private def alternating : ℕ → ℝ := fun t => if t % 2 = 0 then 0 else 2

example : sampleMean alternating 4 = 1 := by
  norm_num [sampleMean, alternating, Finset.sum_range_succ]

example : sampleLagOneAutocorrelation alternating 4 = -3 / 4 := by
  norm_num [sampleLagOneAutocorrelation, sampleMean, alternating, Finset.sum_range_succ]

example : naiveNuEstimate alternating 4 = 7 / 4 := by
  norm_num [naiveNuEstimate, sampleLagOneAutocorrelation, sampleMean, alternating,
    Finset.sum_range_succ]

/-- A constant series has zero sample variance, so its lag-one autocorrelation is `0` and the
naive endemic estimate is its mean. -/
example (c : ℝ) (T : ℕ) (hT : 0 < T) :
    sampleLagOneAutocorrelation (fun _ => c) T = 0 ∧ naiveNuEstimate (fun _ => c) T = c := by
  have hm : sampleMean (fun _ => c) T = c := by
    rw [sampleMean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hr : sampleLagOneAutocorrelation (fun _ => c) T = 0 := by
    simp [sampleLagOneAutocorrelation, hm]
  exact ⟨hr, by rw [naiveNuEstimate, hr, hm, sub_zero, mul_one]⟩

/-! ### The limits at the values the page quotes -/

/-- For `π = φ = 1/2`, `τ̃ = (1/2) / (1/2 + (1/2)(3/4)) = 4/7` and the limit of `φ̂` is
`2/7 ≈ 0.286`. -/
example : tauTilde (1 / 2) (1 / 2) = 4 / 7 ∧ phiLimit (1 / 2) (1 / 2) = 2 / 7 := by
  norm_num [phiLimit, tauTilde]

/-- For `π = 4/5` and `φ = 1/2`, `τ̃ = 16/19` and the limit of `ν̂` is `88/95 · ν ≈ 0.926 ν`. -/
example (ν : ℝ) : tauTilde (4 / 5) (1 / 2) = 16 / 19 ∧ nuLimit (4 / 5) (1 / 2) ν = 88 / 95 * ν := by
  refine ⟨by norm_num [tauTilde], ?_⟩
  norm_num [nuLimit, tauTilde]
  ring

/-- Complete reporting (`π = 1`) leaves both limits at the true parameters. -/
example (φ ν : ℝ) (hφ : φ < 1) : phiLimit 1 φ = φ ∧ nuLimit 1 φ ν = ν := by
  have h : (1 - φ) ≠ 0 := by linarith
  refine ⟨by simp [phiLimit, tauTilde], ?_⟩
  simp only [nuLimit, tauTilde]
  field_simp
  ring

/-- For `π = 4/5` and `φ = 4/5`, `φ² + πφ = 32/25 > 1`, so the endemic rate is overestimated;
the threshold is `(√(16/25 + 4) - 4/5) / 2 < 4/5`. -/
example (ν : ℝ) (hν : 0 < ν) : ν < nuLimit (4 / 5) (4 / 5) ν := by
  rw [lt_nuLimit_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) hν]
  norm_num

example : (Real.sqrt ((4 / 5 : ℝ) ^ 2 + 4) - 4 / 5) / 2 < 4 / 5 := by
  rw [← one_lt_sq_add_mul_iff (by norm_num) (by norm_num)]
  norm_num

/-- For `φ = 1/2 < (√5 - 1)/2`, the derivative at complete reporting is
`(1 - 1/2 - 1/4) ν = ν/4 > 0`, and at `π = 1/2` the sign polynomial is positive. -/
example : 0 < derivSignPoly (1 / 2) (1 / 2) := by
  norm_num [derivSignPoly]

example : nuLimitDeriv 1 (1 / 2) 4 = 1 := by
  norm_num [nuLimitDeriv]

/-- For `φ = 9/10 > (√5 - 1)/2`, the sign polynomial at `π = 9/10` is negative, so the limit of
`ν̂` decreases in `π` there. -/
example : derivSignPoly (9 / 10) (9 / 10) < 0 := by
  norm_num [derivSignPoly]

/-! ### A degenerate instance of the model predicate

With `ν = φ = 0`, outside the parameters the wanted statement assumes, the true counts are
identically zero, which is a stationary Poisson autoregression, and so are their thinnings. This
checks that the predicate's conditions fit together; it is not a witness for `ν > 0`. -/

example (π : I) :
    IsThinnedPoissonAutoregression (Measure.dirac ()) (fun _ _ => 0) (fun _ _ => 0) 0 0 π where
  measurable_X _ := measurable_const
  measurable_Y _ := measurable_const
  joint_real T x y := by
    have hpois (n : ℕ) : (poissonMeasure 0).real {n} = if n = 0 then 1 else 0 := by
      rw [poissonMeasure_real_singleton]
      split_ifs with h <;> simp [h]
    have hbin (k : ℕ) : (binomial 0 π).real {k} = if k = 0 then 1 else 0 := by
      rw [binomial_real_singleton]
      split_ifs with h
      · simp [h]
      · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h)]
        simp
    simp only [zero_mul, add_zero]
    by_cases hA : ∀ t ≤ T, (0 : ℕ) = x t ∧ (0 : ℕ) = y t
    · have hx (t : ℕ) (ht : t ≤ T) : x t = 0 := (hA t ht).1.symm
      have hy (t : ℕ) (ht : t ≤ T) : y t = 0 := (hA t ht).2.symm
      have h1 : ∏ t ∈ range T, (poissonMeasure 0).real {x (t + 1)} = 1 :=
        Finset.prod_eq_one fun t ht => by
          rw [hpois]
          simp [hx _ (Finset.mem_range.mp ht)]
      have h2 : ∏ t ∈ range (T + 1), (binomial (x t) π).real {y t} = 1 :=
        Finset.prod_eq_one fun t ht => by
          have ht' : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          rw [hx t ht', hbin]
          simp [hy t ht']
      simp [Set.indicator, hx 0 (Nat.zero_le _), h1, h2]
      exact hA
    · have hA' := hA
      push Not at hA'
      have hL : (Measure.dirac ()).real {ω : Unit | ∀ t ≤ T, (0 : ℕ) = x t ∧ (0 : ℕ) = y t} =
          0 := by
        simp [hA]
      rw [hL]
      by_cases hx : ∀ t ≤ T, x t = 0
      · obtain ⟨t, ht, hy⟩ := hA'
        have hyt : y t ≠ 0 := fun h => hy (hx t ht).symm h.symm
        have : ∏ s ∈ range (T + 1), (binomial (x s) π).real {y s} = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
            (by rw [hx t ht, hbin]; simp [hyt])
        rw [this, mul_zero]
      · push Not at hx
        obtain ⟨s, hs, hxs⟩ := hx
        rcases s with _ | t
        · simp [Ne.symm hxs]
        · have : ∏ u ∈ range T, (poissonMeasure 0).real {x (u + 1)} = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr hs)
              (by rw [hpois]; simp [hxs])
          rw [this, mul_zero, zero_mul]
  stationary _ := rfl

end Domains.Biology.Epidemiology.UnderReportedPoissonAutoregression.Tests
