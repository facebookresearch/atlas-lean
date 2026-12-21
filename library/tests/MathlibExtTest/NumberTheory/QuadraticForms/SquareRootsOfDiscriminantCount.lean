/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.SquareRootsOfDiscriminantCount

/-! Tests for `MathlibExt.NumberTheory.QuadraticForms.SquareRootsOfDiscriminantCount`. -/

open MetaMathlibExt

namespace SquareRootsOfDiscriminantCountTest

#check @card_filter_sq_sub_dvd_eq_nu

/-- `D = -4` is fundamental: `-4 = 4 · (-1)` with `-1 ≡ 3 (mod 4)` squarefree. -/
theorem isFundamentalDiscriminant_neg_four : IsFundamentalDiscriminant (-4) :=
  Or.inr ⟨-1, by norm_num, by simp, by norm_num⟩

/-- For `D = -4` and `n = 5` (`χ_{-4}(5) = 1`), the residues `β` modulo `10` with
`β² ≡ -4 (mod 20)` are `4` and `6`, and `ν_{-4}(5) = 2`. -/
example : (((Finset.range (2 * 5)).filter fun b : ℕ => (4 * 5 : ℤ) ∣ (b : ℤ) ^ 2 - (-4)).card : ℤ) =
    2 := by
  decide

/-- The count for `D = -4`, `n = 5` is `ν_{-4}(5)`. -/
example : AbsMoebiusKronecker.nu (-4) 5 = 2 := by
  rw [← card_filter_sq_sub_dvd_eq_nu isFundamentalDiscriminant_neg_four (by norm_num)]
  decide

end SquareRootsOfDiscriminantCountTest
