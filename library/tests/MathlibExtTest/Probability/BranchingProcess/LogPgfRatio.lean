/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogPgfRatio
import MathlibExt.Probability.BranchingProcess.FractionalLinearBounds

/-!
# Two supercritical offspring laws

For deterministic binary branching the generating function is a monomial. Mixing zero and
three offspring instead gives a nonconstant logarithmic ratio with a nonintegral limit.
-/

public section

open MeasureTheory Filter Topology MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open scoped ENNReal

namespace MathlibExtTest.Probability.GaltonWatson

-- On the open interval the termwise derivative agrees with the derivative of the monomial.
example : HasDerivAt (fun s : ℝ => s ^ 2) 1 (1 / 2) := by
  have h := hasDerivAt_pgf (Measure.dirac 2) (x := 1 / 2) (by norm_num)
  have hf : pgf id (Measure.dirac 2) = fun s : ℝ => s ^ 2 := by ext s; simp [pgf]
  rw [hf, tsum_eq_single 2] at h
  · simpa using h
  · intro k hk
    simp [measureReal_def, Set.indicator, Ne.symm hk]

/-- **Logarithmic ratio of the offspring generating function near 1.**
When every individual has two offspring, the ratio for $f(s)=s^2$ tends to $2$. -/
theorem binary_log_ratio :
    Tendsto (fun s : ℝ => Real.log (s ^ 2) / Real.log s) (𝓝[<] 1) (𝓝 2) := by
  simpa [pgf, mean] using tendsto_log_pgf_div_log (Measure.dirac 2)
    (by norm_num [mean]) (by simp [mean])

/-- **Logarithmic ratio of the offspring generating function near 1.**
When zero and three offspring are equally likely, the ratio for $f(s)=(1+s^3)/2$ tends to $3/2$. -/
theorem two_point_log_ratio : Tendsto (fun s : ℝ => Real.log ((1 + s ^ 3) / 2) / Real.log s)
    (𝓝[<] 1) (𝓝 (3 / 2)) := by
  let ν : Measure ℕ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 3)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    norm_num [ν, smul_apply, add_apply]
    simpa only [one_div] using ENNReal.add_halves 1
  have hm : mean ν = 3 / 2 := by
    simp [ν, mean, lintegral_smul_measure, lintegral_add_measure, div_eq_mul_inv, mul_comm]
  have hf (s : ℝ) : pgf id ν s = (1 + s ^ 3) / 2 := by
    simp only [pgf, ν, id_eq, integral_smul_measure]
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp [div_eq_mul_inv, mul_comm]
  have hsuper : 1 < mean ν := by
    rw [hm, ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]
    norm_num
  simpa [hf, hm] using tendsto_log_pgf_div_log ν hsuper (by rw [hm]; finiteness)

end MathlibExtTest.Probability.GaltonWatson
