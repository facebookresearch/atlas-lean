/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BalancingRepdigitBalancingNumConcatThreeRepdigits

/-!
# Tests for `MetaMathlibExt.balancingNum_concatThreeRepdigits`

Both values of the conclusion occur ($B_4 = 204$ and $B_5 = 1189$), and the theorem rules out
$B_3 = 35$ and $B_6 = 6930$.
-/

namespace MathlibExtTest.NumberTheory.BalancingRepdigitBalancingNumConcatThreeRepdigits

open MetaMathlibExt

/-- $1189$, with blocks $11$, $8$ and $9$, is a concatenation of three repdigits. -/
theorem isConcatThreeRepdigits_eleven_eighty_nine : IsConcatThreeRepdigits 1189 :=
  ⟨1, 8, 9, 2, 1, 1, by decide⟩

/-- $B_4 = 204$ is a concatenation of three repdigits; the theorem gives the value $204$. -/
example : balancingNum 4 = 204 ∨ balancingNum 4 = 1189 :=
  balancingNum_concatThreeRepdigits 4
    (by rw [show (balancingNum 4).toNat = 204 from rfl]; exact isConcatThreeRepdigits_twoZeroFour)

/-- $B_5 = 1189$ is a concatenation of three repdigits; the theorem gives the value $1189$. -/
example : balancingNum 5 = 204 ∨ balancingNum 5 = 1189 :=
  balancingNum_concatThreeRepdigits 5
    (by rw [show (balancingNum 5).toNat = 1189 from rfl]
        exact isConcatThreeRepdigits_eleven_eighty_nine)

/-- $B_3 = 35$ is not a concatenation of three repdigits. -/
example : ¬ IsConcatThreeRepdigits 35 := by
  intro h
  have h3 : balancingNum 3 = 35 := rfl
  have := balancingNum_concatThreeRepdigits 3 (by rw [h3]; exact h)
  omega

/-- $B_6 = 6930$ is not a concatenation of three repdigits. -/
example : ¬ IsConcatThreeRepdigits 6930 := by
  intro h
  have h6 : balancingNum 6 = 6930 := rfl
  have := balancingNum_concatThreeRepdigits 6 (by rw [h6]; exact h)
  omega

end MathlibExtTest.NumberTheory.BalancingRepdigitBalancingNumConcatThreeRepdigits
