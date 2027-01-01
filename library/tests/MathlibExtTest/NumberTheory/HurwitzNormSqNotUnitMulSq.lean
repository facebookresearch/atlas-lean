/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzNormSqNotUnitMulSq
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquareConverse

/-! # The scalar witness at seven and the counting witness at twenty-five -/

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)

set_option quotPrecheck false in
local notation "IsUnitMulSq" Q:max r:max => ∃ U ∈ 𝐇, Quaternion.normSq U = 1 ∧
  ∃ R ∈ 𝐇, Quaternion.normSq R = ((r : ℕ) : ℚ) ∧ Q = U * R ^ 2

example : ¬ IsUnitMulSq ((7 : ℚ) : Quaternion ℚ) 7 := by
  have h7 : ¬ ∃ a b c : ℕ, 7 = a ^ 2 + b ^ 2 + c ^ 2 := by
    rintro ⟨a, b, c, h⟩
    exact Nat.not_exists_four_pow_mul_eight_mul_add_seven_of_exists_three_squares 7
      ⟨a, b, c, h.symm⟩ ⟨0, 0, by decide⟩
  exact (exists_hurwitz_norm_sq_not_unit_mul_sq 7 (by decide) (Or.inl h7)).2 h7

example : ∃ Q ∈ 𝐇, Quaternion.normSq Q = 625 ∧ ¬ IsUnitMulSq Q 25 := by
  exact (exists_hurwitz_norm_sq_not_unit_mul_sq 25 (by decide)
    (Or.inr ⟨25, by decide, by decide, dvd_refl _⟩)).1

end MetaMathlibExt
