/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.OptimalAdditiveContract
public import DomainsTest.Economics.AdditiveContracts

/-!
# A two-item search against arbitrary binary wages

The search returns a rational commission on the succinct input. The comparison here is against
all nonnegative real schedules, including a payment on failure, and all weak best responses.
-/

public section

namespace DomainsTest.Economics.OptimalAdditiveContract

open DomainsTest.Economics.AdditiveContracts
open Domains.Economics

/-- In the exercise instance the maximum profit is three eighths even against unrestricted
binary contracts, not merely against competing commissions. -/
theorem two_items_unrestricted (w : Fin 2 → ℝ) (hw : HiddenAction.Model.LimitedLiability w)
    (S : Finset (Fin 2)) (hS : (twoItems.ratCast ℝ).toHiddenAction.BestResponse w S) :
    (twoItems.ratCast ℝ).toHiddenAction.profit w S ≤ 3 / 8 := by
  have h := twoItems.optimalShare_unrestricted.2 w hw S hS
  refine h.trans ?_
  exact exercise_twoItems_binary_optimum _ twoItems.ratCast_optimalShare_hiddenAction.1.1
    twoItems.ratCast_optimalShare_hiddenAction.1.2 _ twoItems.optimalShare_unrestricted.1.1

end DomainsTest.Economics.OptimalAdditiveContract
