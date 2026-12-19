/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.RsjEveryDocument
import Mathlib.Tactic.NormNum

/-!
# Tests for the Robertson–Spärck Jones weight of a term in every document

Concrete instances of `Cslib.InformationRetrieval.rsj_self_eq_neg_log_and_neg`
at the non-degenerate `N = 3`: the value corollary `rsj 3 3 = -Real.log 7`,
the negativity `rsj 3 3 < 0`, and their combination `-Real.log 7 < 0`.
-/

namespace CSLibExtTest.ComputerScience.RsjEveryDocument

/-- At `N = 3` the equality gives the computed value `rsj 3 3 = -Real.log 7`. -/
theorem rsj_three_eq_neg_log_seven :
    Cslib.InformationRetrieval.rsj 3 3 = -Real.log 7 := by
  have h := (Cslib.InformationRetrieval.rsj_self_eq_neg_log_and_neg 3 (by decide)).1
  have h7 : (2 : ℝ) * ((3 : ℕ) : ℝ) + 1 = 7 := by norm_num
  rwa [h7] at h

/-- At `N = 3` the weight is strictly negative. -/
theorem rsj_three_neg : Cslib.InformationRetrieval.rsj 3 3 < 0 :=
  (Cslib.InformationRetrieval.rsj_self_eq_neg_log_and_neg 3 (by decide)).2

/-- Combining both conjuncts at `N = 3` gives `-Real.log 7 < 0`. -/
theorem neg_log_seven_neg : -Real.log 7 < 0 := by
  rw [← rsj_three_eq_neg_log_seven]
  exact rsj_three_neg

end CSLibExtTest.ComputerScience.RsjEveryDocument
