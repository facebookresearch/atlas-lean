/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExtTest.Computability.Languages.ContextFree.MaxProductCKY

/-!
# CKY on an interior span

Only the middle terminal of `false true false` has positive weight in `lexG`.
This checks both endpoints of the one-based inclusive span against a literal yield.
-/

open Cslib.Language Cslib.MaxProductCKYWanted

namespace CSLibExtTest.Computability.Languages.ContextFree.MaxProductCKY

/-- The score at position two is the maximum for trees yielding `[true]`, and equals one. -/
theorem middle_score :
    let π := (max_product_cky_score Bool lexG lexG_cnf lexG_noempty lexWeight
      lexWeight_normalized 3 (by decide) ![false, true, false]).1
    let trees := {t : PDerivTree lexG.NT Bool | IsValidTree Bool lexG t ∧ t.rootOf = () ∧
      t.yieldOf = [true]}
    IsGreatest ((fun t => t.weightOf lexWeight) '' trees) (π 2 2 ()) ∧ π 2 2 () = 1 := by
  have hr : (⟨(), [Symbol.terminal true]⟩ : ContextFreeRule Bool lexG.NT) ∈ lexG.rules := by
    simp [lexG_rules]
  constructor
  · exact (max_product_cky_score_isGreatest Bool lexG lexG_cnf lexG_noempty lexWeight
      lexWeight_normalized 3 (by decide) ![false, true, false] 2 2 (by decide) le_rfl
      (by decide) ()).1 ⟨.leaf () true, hr, rfl, rfl⟩
  · refine ((max_product_cky_score Bool lexG lexG_cnf lexG_noempty lexWeight
      lexWeight_normalized 3 (by decide) ![false, true, false]).2.1 2 (by decide)
      (by decide) ()).trans ?_
    change leafWeight Bool lexG lexWeight () [true] = 1
    simp [leafWeight, hr, lexWeight]

end CSLibExtTest.Computability.Languages.ContextFree.MaxProductCKY
