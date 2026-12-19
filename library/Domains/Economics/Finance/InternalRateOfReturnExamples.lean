/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.InternalRateOfReturn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cash flows with several internal rates of return

The three flows `(-1, 5, -6)` at dates `0, 1, 2` have exactly two internal rates of return,
`1` and `2`. The flows `(-1, 4, -4)` at the same dates have only one, `1`, even though both
examples have sign pattern negative, positive, negative. An internal rate is a real rate
strictly above `-1` at which the net present value through date `2` is zero.

## References

* ATLAS roadmap, *Cash flows with several internal rates of return*, opening paragraph
  (the two cash-flow examples and their net present value formulas).
-/

public section

namespace MathlibExt.Economics.Finance.InternalRateOfReturn

/-- **Cash flows with several internal rates of return.** At dates `0, 1, 2` let `c₁` have flows
`(-1, 5, -6)` and `c₂` have flows `(-1, 4, -4)`. Both are zero at later dates and both change sign
twice, from negative to positive to negative. For every real rate `r`, `c₁` has net present value
`-1 + 5 / (1 + r) - 6 / (1 + r) ^ 2`, with division by zero equal to zero. For `r > -1`, `c₂`
has net present value `-((r - 1) ^ 2) / (1 + r) ^ 2`. An internal rate of return must be above
`-1` and have zero net present value through date `2`: for `c₁` these rates are exactly `1` and
`2`, and for `c₂` the only such rate is `1`.

Source: ATLAS roadmap, *Cash flows with several internal rates of return*, opening paragraph. -/
theorem nonconventional_irr_examples (r : ℝ) :
    let c₁ : ℕ → ℝ := fun k => ([-1, 5, -6] : List ℝ).getD k 0
    let c₂ : ℕ → ℝ := fun k => ([-1, 4, -4] : List ℝ).getD k 0
    (IsIRR c₁ 2 r ↔ r = 1 ∨ r = 2) ∧
    (IsIRR c₂ 2 r ↔ r = 1) ∧
    npv c₁ 2 r = -1 + 5 / (1 + r) - 6 / (1 + r) ^ 2 ∧
    (-1 < r → npv c₂ 2 r = -((r - 1) ^ 2) / (1 + r) ^ 2) ∧
    c₁ 0 < 0 ∧ 0 < c₁ 1 ∧ c₁ 2 < 0 ∧ c₂ 0 < 0 ∧ 0 < c₂ 1 ∧ c₂ 2 < 0 := by
  intro c₁ c₂
  have h₁ : npv c₁ 2 r = -1 + 5 / (1 + r) - 6 / (1 + r) ^ 2 := by
    norm_num [c₁, npv_eq_initial_add, Finset.sum_range_succ, sub_eq_add_neg]
    ring
  have h₂ : npv c₂ 2 r = -1 + 4 / (1 + r) - 4 / (1 + r) ^ 2 := by
    norm_num [c₂, npv_eq_initial_add, Finset.sum_range_succ, sub_eq_add_neg]
    ring
  have hden (hr : -1 < r) : 1 + r ≠ 0 := by
    simpa only [add_comm r 1] using (neg_lt_iff_pos_add.mp hr).ne'
  have h₁factor (hr : -1 < r) : npv c₁ 2 r = -((r - 1) * (r - 2)) / (1 + r) ^ 2 := by
    rw [h₁]
    field_simp [hden hr]
    ring
  have h₂factor (hr : -1 < r) : npv c₂ 2 r = -((r - 1) ^ 2) / (1 + r) ^ 2 := by
    rw [h₂]
    field_simp [hden hr]
    ring
  refine ⟨?_, ?_, h₁, h₂factor, by norm_num [c₁, c₂]⟩
  · rw [isIRR_iff]
    constructor
    · rintro ⟨hr, hz⟩
      simpa [h₁factor hr, div_eq_zero_iff, pow_ne_zero 2 (hden hr), mul_eq_zero, sub_eq_zero]
        using hz
    · rintro (rfl | rfl) <;> norm_num [h₁]
  · rw [isIRR_iff]
    constructor
    · rintro ⟨hr, hz⟩
      simpa [h₂factor hr, div_eq_zero_iff, pow_ne_zero 2 (hden hr), sub_eq_zero] using hz
    · rintro rfl
      norm_num [h₂]

end MathlibExt.Economics.Finance.InternalRateOfReturn
