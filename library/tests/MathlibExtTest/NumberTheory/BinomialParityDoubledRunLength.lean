/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialParityDoubledRunLength

namespace MetaMathlibExt

-- Zero has no runs; the only summand is at k = 0.
example : (∑ k ∈ Finset.range 1, ((0 + 3 * k).choose (6 * k) * (0 : ℕ).choose k) % 2) = 1 := by
  decide

-- A singleton run contributes 1. The summand with k = 1 does not survive the final carry.
example : (∑ k ∈ Finset.range 2, ((1 + 3 * k).choose (6 * k) * (1 : ℕ).choose k) % 2) = 1 := by
  decide

set_option maxRecDepth 4096 in
-- In 11011₂, both runs have length 2. The odd summands are at k = 0, 1, 8, 9.
example : (∑ k ∈ Finset.range 28, ((27 + 3 * k).choose (6 * k) * (27 : ℕ).choose k) % 2) = 4 := by
  simp only [Nat.choose_eq_fast_choose]
  decide

-- For 1011₂, check the two sides separately, using the public value lemma for the transform.
example : (∑ k ∈ Finset.range 12, ((11 + 3 * k).choose (6 * k) * (11 : ℕ).choose k) % 2) = 2 := by
  simp only [Nat.choose_eq_fast_choose]
  decide

example : runLengthTransform (fun i => (i / 2 + 1 : ℤ)) 11 = 2 := by
  rw [runLengthTransform_eleven]
  decide

-- Client of the public theorem.
example : ((∑ k ∈ Finset.range 12,
    ((11 + 3 * k).choose (6 * k) * (11 : ℕ).choose k) % 2 : ℕ) : ℤ) = 2 := by
  rw [runLengthTransform_choose_add_three_mul_six_mul_doubled, runLengthTransform_eleven]
  decide

-- The empty input has one summand, the choice of zero out of zero.
example : (∑ k ∈ Finset.range 1, ((8 * k - 2 * 0).choose (0 + k) * (0 : ℕ).choose k) % 2) = 1 := by
  decide

-- The run in 111₂ contributes 1; the odd summand is at k = 3.
example : (∑ k ∈ Finset.range 8, ((8 * k - 2 * 7).choose (7 + k) * (7 : ℕ).choose k) % 2) = 1 := by
  simp only [Nat.choose_eq_fast_choose]
  decide

-- In 1011₂ a length-two run makes the product zero, despite the singleton run.
example : (∑ k ∈ Finset.range 12,
    ((8 * k - 2 * 11).choose (11 + k) * (11 : ℕ).choose k) % 2) = 0 := by
  simp only [Nat.choose_eq_fast_choose]
  decide

example : runLengthTransform (fun i => if i % 3 = 2 then 0 else 1) 11 = 0 := by
  rw [runLengthTransform_eleven]
  decide

-- Client of the periodic run-length theorem.
example : ((∑ k ∈ Finset.range 12,
    ((8 * k - 2 * 11).choose (11 + k) * (11 : ℕ).choose k) % 2 : ℕ) : ℤ) = 0 := by
  rw [runLengthTransform_choose_eight_mul_sub_period_three, runLengthTransform_eleven]
  decide

-- The empty expansion contributes 1.
example : (∑ k ∈ Finset.range 1, ((6 * k).choose (0 + 3 * k) * (0 : ℕ).choose k) % 2) = 1 := by
  decide

example : runLengthTransform (fun i => if Even i then 1 else (i / 2 + 1 : ℤ)) 0 = 1 :=
  runLengthTransform_zero _

-- A single run of length 3 contributes 2; the odd products are at k = 3 and k = 5.
private theorem alternating_sum_seven :
    (∑ k ∈ Finset.range 8, ((6 * k).choose (7 + 3 * k) * (7 : ℕ).choose k) % 2) = 2 := by
  simp only [Nat.choose_eq_fast_choose]
  decide

-- 1011₂ has one run of length 1 and one of length 2. The only odd product is at k = 9.
example : (∑ k ∈ Finset.range 12, ((6 * k).choose (11 + 3 * k) * (11 : ℕ).choose k) % 2) = 1 := by
  simp only [Nat.choose_eq_fast_choose]
  decide

example : runLengthTransform (fun i => if Even i then 1 else (i / 2 + 1 : ℤ)) 11 = 1 := by
  rw [runLengthTransform_eleven]
  decide

-- Client of the public theorem at a value where the transform is not 1.
example : runLengthTransform (fun i => if Even i then 1 else (i / 2 + 1 : ℤ)) 7 = 2 := by
  rw [← runLengthTransform_choose_six_mul_alternating, alternating_sum_seven]
  rfl

end MetaMathlibExt
