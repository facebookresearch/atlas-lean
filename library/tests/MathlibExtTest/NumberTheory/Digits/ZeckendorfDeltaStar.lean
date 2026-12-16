/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStar

/-!
# Boundary cases for the Zeckendorf ratio

Test the left endpoint of the defining interval at the first allowed increment, and the
maximal-block branch of the numerator when the first digit exceeds the smaller alphabet.
-/

namespace MathlibExtTest.ZeckendorfDeltaStar

open MetaMathlibExt

private def first (a i : ℕ) := if i = 0 then a else 0

example {Q Q' : ℕ → ℝ} (hQ' : IsLStarFundamentalSequence [3, 1] Q') :
    zeckendorfDeltaStar [1, 0] [3, 1] Q Q' 1 = 0 := by
  rw [zeckendorfDeltaStar, dite_eq_right]
  rintro ⟨m, -, h⟩
  exact h.not_ge (pow_le_one₀ (hQ'.pos 0).le (hQ'.mem_Ioo 0).2.le)

example {Q : ℕ → ℝ} (hQ : IsLStarFundamentalSequence [1, 0] Q) :
    zeckendorfRealEval Q (zeckendorfRevBar [1, 0] (first 2)) = 1 := by
  have h : ¬ DescLexLT (first 2) (maxLStarBlock [1, 0] 0) := by
    rintro ⟨i, hi, heq⟩
    cases i with
    | zero => exact absurd hi (by decide)
    | succ i => exact absurd (heq 0 (Nat.succ_pos i)) (by decide)
  rw [zeckendorfRevBar_of_not_descLexLT _ h]
  simpa [zeckendorfRealEval] using (hQ.maxBlock (by decide) (by decide) 0).1.tsum_eq

example (hp : IsPeriodicZeckendorfPair [1, 0] [3, 1]) {Q Q' : ℕ → ℝ}
    (hQ : IsLStarFundamentalSequence [1, 0] Q) (hQ' : IsLStarFundamentalSequence [3, 1] Q') :
    let m := zeckendorfGenericExponent Q Q' - 1
    let y := zeckendorfRealEval Q (zeckendorfRevBar [1, 0] (first 1))
    let g := Real.logb (Q' 0) (Q 0)
    zeckendorfDeltaStar [1, 0] [3, 1] Q Q' (Q' 0) = y / Q' 0 ^ g ∧
      y / Q' 0 ^ g < (y + Q m) / (Q' 0 + Q' m) ^ g := by
  have hmem : first 1 ∈ lStarCollection [3, 1] := by
    refine ⟨fun h => absurd (congrFun h 0) (by decide), {(0, 0)}, ?_⟩
    apply isLStarBlockSum_iff.mpr
    refine ⟨by simp, ?_, ?_⟩
    · simp only [Set.mem_singleton_iff, forall_eq]
      exact ⟨le_rfl, by simp, by decide⟩
    · intro i hi
      have hi0 : i = 0 := by by_contra h; exact hi (ite_eq_right h)
      subst i
      exact Set.mem_iUnion₂.mpr ⟨(0, 0), rfl, by decide⟩
  have hx : zeckendorfRealEval Q' (first 1) = Q' 0 := by
    simp [zeckendorfRealEval, first, ite_mul]
  simpa only [hx] using zeckendorfDeltaStar_lt_add_fundamental hp hQ hQ' hmem hx.ge
    (m := zeckendorfGenericExponent Q Q' - 1) (by omega)

-- The slope may equal the threshold even though the conclusion is strict.
example {L L' : List ℕ} (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ}
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L') (hx : Q' 0 ≤ zeckendorfRealEval Q' ε)
    {d : ℝ} (hd : 0 < d) :
    zeckendorfRealEval Q (zeckendorfRevBar L ε) / zeckendorfRealEval Q' ε ^ Real.logb (Q' 0) (Q 0) <
      (zeckendorfRealEval Q (zeckendorfRevBar L ε) +
        (Q 0 / Q' 0) ^ zeckendorfGenericExponent Q Q' * d) /
        (zeckendorfRealEval Q' ε + d) ^ Real.logb (Q' 0) (Q 0) := by
  apply div_rpow_lt_add_div_add_rpow_of_genericBound hp hQ hQ' hε hx hd
  · exact mul_pos (pow_pos (div_pos (hQ.pos 0) (hQ'.pos 0)) _) hd
  · rw [mul_div_cancel_right₀ _ hd.ne']

example : zeckendorfRevBar [1, 1, 0] (Pi.single 0 1) = Pi.single 0 1 := by
  apply zeckendorfRevBar_eq_of_forall_tail (by simp)
  intro b
  by_cases hb : b = 0
  · subst b
    refine ⟨1, by decide, by decide, fun i _ hi => ?_⟩
    rw [show i = 0 by omega]
    decide
  · refine ⟨b, le_rfl, ?_, fun i hi hi' => (hi'.not_ge hi).elim⟩
    rw [maxLStarBlock_of_le le_rfl, Pi.single_eq_of_ne hb, Nat.sub_self, Nat.zero_mod]
    decide

end MathlibExtTest.ZeckendorfDeltaStar
