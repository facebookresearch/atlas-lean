/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsIsMinOnZeckendorfDeltaStar

/-!
# Tests for the minimum of the Zeckendorf ratio
-/

namespace MathlibExtTest.NumberTheory.Digits
namespace ZeckendorfBinaryExpansionExistsIsMinOnZeckendorfDeltaStar

open MetaMathlibExt

variable {L L' : List ℕ} (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ}
  (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')

include hp hQ hQ' in
example (h : zeckendorfGenericExponent Q Q' ≤ 2) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ zeckendorfDeltaStar L L' Q Q' y := by
  obtain ⟨hmin, heq⟩ := (exists_isMinOn_zeckendorfDeltaStar hp hQ hQ').2 h
  exact heq.ge.trans (hmin hy)

include hp hQ hQ' in
example (h : zeckendorfGenericExponent Q Q' = 3) :
    ∃ a b : ℕ, IsMinOn (zeckendorfDeltaStar L L' Q Q') (Set.Ioo 0 1)
      (a * Q' 0 + b * Q' 1) := by
  obtain ⟨x, _, hx, hmin⟩ := (exists_isMinOn_zeckendorfDeltaStar hp hQ hQ').1
  refine ⟨x 0, x 1, ?_⟩
  have he : zeckendorfRealEval Q' x = x 0 * Q' 0 + x 1 * Q' 1 := by
    unfold zeckendorfRealEval
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro i hi
      rw [hx i (by simp at hi; omega), Nat.cast_zero, zero_mul]
  rwa [← he]

end ZeckendorfBinaryExpansionExistsIsMinOnZeckendorfDeltaStar
end MathlibExtTest.NumberTheory.Digits
