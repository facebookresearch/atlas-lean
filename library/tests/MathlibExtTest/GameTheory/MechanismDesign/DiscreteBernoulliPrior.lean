/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DiscreteBernoulliPrior
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MeasureTheory Set ProbabilityTheory unitInterval

/-! # Tests for the two-point prior with high value `4` and weight `1/4` -/

/-- The weight `1/4` as a point of the unit interval. -/
noncomputable def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

-- Both listed masses are the probabilities of the Bernoulli law with values 4 and 0.
example : (bernoulliMeasure (4 : ℝ) 0 quarter).real
    {(reciprocalBernoulliPrior 4 (by norm_num)).value 0} = 3 / 4 := by
  rw [reciprocalBernoulliPrior_mass_eq (by norm_num) (by norm_num [quarter])]
  norm_num [reciprocalBernoulliPrior]

example : (bernoulliMeasure (4 : ℝ) 0 quarter).real
    {(reciprocalBernoulliPrior 4 (by norm_num)).value 1} = 1 / 4 := by
  rw [reciprocalBernoulliPrior_mass_eq (by norm_num) (by norm_num [quarter])]
  norm_num [reciprocalBernoulliPrior]

-- At the knot q = 1/4 the raw quantile is the high value (a sale at equality counts);
-- just above it the raw quantile drops to 0.
example : IsGreatest {v : ℝ | (v = 0 ∨ v = 4) ∧
    1 / 4 ≤ (bernoulliMeasure (4 : ℝ) 0 quarter).real (Ici v)} 4 := by
  have h := reciprocalBernoulliUpperQuantile_isGreatest (h := 4) (q := 1 / 4) (by norm_num)
    (w := quarter) (by norm_num [quarter]) (by norm_num)
  rwa [reciprocalBernoulliUpperQuantile, ite_eq_left (show (1 / 4 : ℝ) ≤ 4⁻¹ by norm_num)] at h

example : IsGreatest {v : ℝ | (v = 0 ∨ v = 4) ∧
    1 / 2 ≤ (bernoulliMeasure (4 : ℝ) 0 quarter).real (Ici v)} 0 := by
  have h := reciprocalBernoulliUpperQuantile_isGreatest (h := 4) (q := 1 / 2) (by norm_num)
    (w := quarter) (by norm_num [quarter]) (by norm_num)
  rwa [reciprocalBernoulliUpperQuantile, ite_eq_right (show ¬ (1 / 2 : ℝ) ≤ 4⁻¹ by norm_num)] at h

-- The polygon and the raw curve disagree at q = 1/2: 2/3 against 0.
example : reciprocalBernoulliPolygon 4 (1 / 2) = 2 / 3 := by
  norm_num [reciprocalBernoulliPolygon]

example : (1 / 2 : ℝ) * reciprocalBernoulliUpperQuantile 4 (1 / 2) = 0 := by
  norm_num [reciprocalBernoulliUpperQuantile]

-- The atom: no density, also when both values coincide.
example : ¬ (bernoulliMeasure (4 : ℝ) 0 quarter).AbsolutelyContinuous volume :=
  bernoulliMeasure_not_absolutelyContinuous (by norm_num [quarter])

example : ¬ (bernoulliMeasure (3 : ℝ) 3 quarter).AbsolutelyContinuous volume :=
  bernoulliMeasure_not_absolutelyContinuous (by norm_num [quarter])
