/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexampleTendstoLogDerivCampbellFDivLog

/-!
# Tests for the growth exponent of the derivative of Campbell's interpolation

## Main results

In the namespace
`MathlibExtTest.NumberTheory.Digits.SzuszVolkmannCounterexampleTendstoLogDerivCampbellFDivLog`:

* `test_sub_one_tendsto_zero`: the logarithmic ratio minus one tends to zero.
* `test_eventually_between_zero_and_two`: the logarithmic ratio is eventually strictly
  between zero and two.

These are corollaries of `MetaMathlibExt.tendsto_log_deriv_campbellF_div_log`.

Source: John M. Campbell, *A Counterexample to a Purported Construction of Normal Numbers*,
Journal of Integer Sequences 29 (2026), Article 26.3.4, Lemma 7
(`jis-2026-26.3.4-lem-7`).
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.Digits

namespace SzuszVolkmannCounterexampleTendstoLogDerivCampbellFDivLog

open MetaMathlibExt

/-- The logarithmic ratio centered at its limit tends to zero. -/
theorem test_sub_one_tendsto_zero :
    Filter.Tendsto (fun x => Real.log (deriv campbellF x) / Real.log x - 1) Filter.atTop
      (nhds 0) :=
  tendsto_sub_nhds_zero_iff.mpr tendsto_log_deriv_campbellF_div_log

/-- The logarithmic ratio is eventually strictly between zero and two. -/
theorem test_eventually_between_zero_and_two :
    ∀ᶠ x in Filter.atTop, 0 < Real.log (deriv campbellF x) / Real.log x ∧
      Real.log (deriv campbellF x) / Real.log x < 2 := by
  have h1 := tendsto_log_deriv_campbellF_div_log.eventually
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))
  have h2 := tendsto_log_deriv_campbellF_div_log.eventually
    (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))
  exact h1.and h2

end SzuszVolkmannCounterexampleTendstoLogDerivCampbellFDivLog

end MathlibExtTest.NumberTheory.Digits
