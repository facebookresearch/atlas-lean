/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialTrials
import Mathlib.Tactic.NormNum

/-!
# Tests for geometric and negative binomial numbers of trials

Concrete masses of `negBinomialTrialsPMF` and `geometricTrialsPMF` (inside and outside the
support, the edge `p = 1`, the `r = 0` convention), the bridge to `negBinomialPMF`, the
first-trial recursion and the convolution at a concrete point, and the normalization, mean and
mode results at concrete parameters.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.NegativeBinomialTrials

/-- Three successes in five trials with `p = 1/2`: `C(4, 2) (1/2)^3 (1/2)^2 = 3/16`. -/
example : negBinomialTrialsPMF 3 (1 / 2) 5 = 3 / 16 := by
  norm_num [negBinomialTrialsPMF, Nat.choose]

/-- Two successes in exactly two trials with `p = 1/3`: `(1/3)^2 = 1/9`. -/
example : negBinomialTrialsPMF 2 (1 / 3) 2 = 1 / 9 := by
  norm_num [negBinomialTrialsPMF]

/-- Fewer trials than successes have mass `0`. -/
example : negBinomialTrialsPMF 3 (1 / 2) 2 = 0 := by
  norm_num [negBinomialTrialsPMF]

/-- At `p = 1` all mass sits at `r` trials. -/
example : negBinomialTrialsPMF 2 1 3 = 0 ∧ negBinomialTrialsPMF 2 1 2 = 1 := by
  norm_num [negBinomialTrialsPMF]

/-- The `r = 0` convention: the value is `(1 - p) ^ d`. -/
example : negBinomialTrialsPMF 0 (1 / 2) 2 = 1 / 4 := by
  norm_num [negBinomialTrialsPMF]

/-- A geometric number of trials with `p = 1/4`: `(1/4)(3/4)^2 = 9/64`. -/
example : geometricTrialsPMF (1 / 4) 3 = 9 / 64 := by
  norm_num [geometricTrialsPMF]

/-- No mass at zero trials. -/
example : geometricTrialsPMF (1 / 4) 0 = 0 := rfl

/-- The geometric law is the case `r = 1`, at a concrete point. -/
example : negBinomialTrialsPMF 1 (1 / 4) 3 = geometricTrialsPMF (1 / 4) 3 := by
  rw [negBinomialTrialsPMF_one]

/-- The shift of the failure-count law: `NB(3, 1/2)` at `1` failure is `3/16`. -/
example : negBinomialPMF 3 (1 / 2) 1 = 3 / 16 := by
  rw [← show ((3 : ℕ) : ℝ) = 3 by norm_num,
    ← negBinomialTrialsPMF_add_eq_negBinomialPMF (by norm_num)]
  norm_num [negBinomialTrialsPMF, Nat.choose]

/-- The first-trial recursion at `r = 2`, `p = 1/2`, `d = 3`: `3/16 = (1/2)(1/8) + (1/2)(1/4)`. -/
example : negBinomialTrialsPMF 3 (1 / 2) 4 =
    (1 - 1 / 2) * negBinomialTrialsPMF 3 (1 / 2) 3 + 1 / 2 * negBinomialTrialsPMF 2 (1 / 2) 3 := by
  norm_num [negBinomialTrialsPMF, Nat.choose]

/-- The first-trial recursion of the geometric law. -/
example : geometricTrialsPMF (1 / 4) 3 = (1 - 1 / 4) * geometricTrialsPMF (1 / 4) 2 + 0 := by
  rw [geometricTrialsPMF_succ]
  norm_num

/-- The convolution at `d = 3`: two geometric numbers of trials with `p = 1/2` sum to `3` with
probability `NB(3; 2, 1/2) = 1/4`. -/
example : ∑ j ∈ range 4, negBinomialTrialsPMF 1 (1 / 2) j * geometricTrialsPMF (1 / 2) (3 - j) =
    1 / 4 := by
  rw [sum_negBinomialTrialsPMF_mul_geometricTrialsPMF le_rfl]
  norm_num [negBinomialTrialsPMF, Nat.choose]

/-- The same convolution term by term. -/
example : ∑ j ∈ range 4, geometricTrialsPMF (1 / 2) j * geometricTrialsPMF (1 / 2) (3 - j) =
    1 / 4 := by
  norm_num [sum_range_succ, geometricTrialsPMF]

/-- The masses of `NB(3, 1/2)` in trials sum to `1`. -/
example : ∑' d, negBinomialTrialsPMF 3 (1 / 2) d = 1 :=
  (hasSum_negBinomialTrialsPMF (by norm_num) (by norm_num) (by norm_num)).tsum_eq

/-- The mean number of trials of `NB(3, 1/2)` is `6`. -/
example : ∑' d : ℕ, (d : ℝ) * negBinomialTrialsPMF 3 (1 / 2) d = 6 := by
  rw [(hasSum_mul_negBinomialTrialsPMF (by norm_num) (by norm_num) (by norm_num)).tsum_eq]
  norm_num

/-- The mean geometric duration at `p = 1/4` is `4`. -/
example : ∑' d : ℕ, (d : ℝ) * geometricTrialsPMF (1 / 4) d = 4 := by
  rw [(hasSum_mul_geometricTrialsPMF (by norm_num) (by norm_num)).tsum_eq]
  norm_num

/-- The geometric masses at `p = 1/4` sum to `1`. -/
example : ∑' d, geometricTrialsPMF (1 / 4) d = 1 :=
  (hasSum_geometricTrialsPMF (by norm_num) (by norm_num)).tsum_eq

/-- Arbitrarily long durations: `100` trials have positive geometric mass at `p = 1/4`. -/
example : 0 < geometricTrialsPMF (1 / 4) 100 :=
  geometricTrialsPMF_pos (by norm_num) (by norm_num) (by norm_num)

/-- The geometric mode: `2` trials are less likely than `1` at `p = 1/4`. -/
example : geometricTrialsPMF (1 / 4) 2 < geometricTrialsPMF (1 / 4) 1 :=
  (geometricTrialsPMF_lt_of_ne_one (by norm_num) (by norm_num) (by norm_num)).1

/-- Every mode of `NB(3, 1/2)` in trials is at least `3`: no `d ≤ 2` is a mode. -/
example (d : ℕ) (hd : ∀ e, negBinomialTrialsPMF 3 (1 / 2) e ≤ negBinomialTrialsPMF 3 (1 / 2) d) :
    3 ≤ d :=
  le_of_forall_negBinomialTrialsPMF_le (by norm_num) hd

/-- For `r = 3`, `p = 1/2` the mode is not at `2`: the mass at `3` is larger. -/
example : negBinomialTrialsPMF 3 (1 / 2) 2 < negBinomialTrialsPMF 3 (1 / 2) 3 := by
  norm_num [negBinomialTrialsPMF]

/-- Positivity beyond the support start, at `r = 3`, `p = 1/2`, `d = 50`. -/
example : 0 < negBinomialTrialsPMF 3 (1 / 2) 50 :=
  negBinomialTrialsPMF_pos (by norm_num) (by norm_num) (by norm_num)

/-- Nonnegativity at a concrete point. -/
example : 0 ≤ negBinomialTrialsPMF 4 (1 / 3) 7 :=
  negBinomialTrialsPMF_nonneg 4 (by norm_num) (by norm_num) 7

end MathlibExtTest.Probability.Distributions.NegativeBinomialTrials
