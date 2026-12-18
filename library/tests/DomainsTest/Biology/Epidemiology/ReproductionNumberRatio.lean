/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.ReproductionNumberRatio

/-!
# Tests for the reproduction-number ratio

Concrete instances of
`Domains.Biology.ReproductionNumberRatio.reproductionNumber_ratio`: the
general identity on a gamma law, the fixed-interval closed form, the three gamma
closed forms, the big-`O` approximation, two distinct gamma ratios, and the
independence of the fixed-interval ratio of `r₁`.
-/

namespace DomainsTest.Biology.ReproductionNumberRatio

open MeasureTheory ProbabilityTheory Asymptotics
open Domains.Biology.ReproductionNumberRatio
open MathlibExt.Biology.Epidemiology.EulerLotka
open scoped Topology

/-- The general identity on a gamma law with shape `2` and rate `3`. -/
example : reproductionNumber (gammaMeasure 2 3) (0.1 + 0.2)
      / reproductionNumber (gammaMeasure 2 3) 0.1
    = mgf id (gammaMeasure 2 3) (-0.1)
      / mgf id (gammaMeasure 2 3) (-(0.1 + 0.2)) := by
  have := isProbabilityMeasure_gammaMeasure (show (0:ℝ) < 2 by norm_num)
    (show (0:ℝ) < 3 by norm_num)
  exact reproductionNumber_ratio.1 _ _ _
    (integrable_exp_mul_gammaMeasure (by norm_num) (by norm_num) (by norm_num))
    (integrable_exp_mul_gammaMeasure (by norm_num) (by norm_num) (by norm_num))

/-- The fixed-interval closed form at `T = 5`. -/
example : reproductionNumber (Measure.dirac 5) (1 + 2)
    / reproductionNumber (Measure.dirac 5) 1 = Real.exp (2 * 5) :=
  reproductionNumber_ratio.2.1 5 1 2

/-- The three gamma closed forms at shape `2`, rate `3`, `r₁ = Δr = 1`. -/
example : reproductionNumber (gammaMeasure 2 3) (1 + 1)
      / reproductionNumber (gammaMeasure 2 3) 1
      = ((1 + (1 + 1) / 3) / (1 + 1 / 3)) ^ (2:ℝ)
    ∧ reproductionNumber (gammaMeasure 2 3) (1 + 1)
      / reproductionNumber (gammaMeasure 2 3) 1
      = Real.exp (2 * Real.log ((3 + (1 + 1)) / (3 + 1)))
    ∧ reproductionNumber (gammaMeasure 2 3) (1 + 1)
      / reproductionNumber (gammaMeasure 2 3) 1
      = (1 + 1 / (3 + 1)) ^ (2:ℝ) :=
  reproductionNumber_ratio.2.2.1 2 3 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The big-`O` approximation at shape `2` and rate `3`. -/
example : (fun p : ℝ × ℝ => (2:ℝ) * Real.log ((3 + (p.1 + p.2)) / (3 + p.1))
      - p.2 * (2 / 3))
      =O[𝓝 (0, 0)] fun p : ℝ × ℝ => |p.2 * (2 / 3)| * ((|p.1| + |p.2|) / 3) :=
  reproductionNumber_ratio.2.2.2.1 2 3 (by norm_num) (by norm_num)

/-- Two distinct gamma ratios at shape `2`, rate `3` and `Δr = 1`. -/
example : ∃ (r₁ r₁' : ℝ), -(3:ℝ) < r₁ ∧ -(3:ℝ) < r₁ + 1 ∧ -(3:ℝ) < r₁'
    ∧ -(3:ℝ) < r₁' + 1
    ∧ reproductionNumber (gammaMeasure 2 3) (r₁ + 1)
        / reproductionNumber (gammaMeasure 2 3) r₁
      ≠ reproductionNumber (gammaMeasure 2 3) (r₁' + 1)
        / reproductionNumber (gammaMeasure 2 3) r₁' :=
  reproductionNumber_ratio.2.2.2.2 2 3 1 (by norm_num) (by norm_num) (by norm_num)

/-- For a fixed generation interval the ratio does not depend on `r₁`. -/
theorem dirac_ratio_indep (T Δr r₁ r₁' : ℝ) :
    reproductionNumber (Measure.dirac T) (r₁ + Δr)
        / reproductionNumber (Measure.dirac T) r₁
      = reproductionNumber (Measure.dirac T) (r₁' + Δr)
        / reproductionNumber (Measure.dirac T) r₁' := by
  rw [reproductionNumber_ratio.2.1, reproductionNumber_ratio.2.1]

end DomainsTest.Biology.ReproductionNumberRatio
