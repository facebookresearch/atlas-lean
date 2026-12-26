/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.StratifiedPlumeHeight
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-!
# A plume with length scale three

For `N = 2` and `F₀ = 648` the three flux scales are 54, 324 and 648.

## i. Overview

At height 12 the example has positive momentum and negative buoyancy flux.
The entrainment coefficient is chosen to satisfy all three balances at this point.
The separate test for an entire rising branch assumes the branch hypotheses.

## ii. Key results

At scaled height 4 the fluxes are `16/25`, `24/25` and `-7/25`.
A branch of height `H` scales to one of height `H/3` with unchanged entrainment.

## iii. Table of contents

- A. Pointwise balances
- B. Normalization of a rising branch

## iv. References

- `PhyslibExt.EarthScience.StratifiedPlumeHeight`
-/

open Real PhyslibExt.EarthScience.StratifiedPlume

/-! ## A. Pointwise balances -/

private lemma example_length : lengthScale 2 648 = 3 := by
  have hN : (0 : ℝ) < 2 := by norm_num
  have hF : (0 : ℝ) < 648 := by norm_num
  apply (pow_left_inj₀ (lengthScale_pos hN hF).le (by norm_num : (0 : ℝ) ≤ 3)
    (by decide : 4 ≠ 0)).mp
  rw [lengthScale_pow_four hN hF]
  norm_num

example :
    let Q : ℝ → ℝ := fun z => 72 / 25 * z
    let M : ℝ → ℝ := fun z => Q z * √(225 - z ^ 2)
    let B : ℝ → ℝ := fun z => 648 - 144 / 25 * z ^ 2
    let α := 36 / 25 / √(π * M 12)
    0 < α ∧ Q 12 / 54 = 16 / 25 ∧ M 12 / 324 = 24 / 25 ∧ B 12 / 648 = -7 / 25 ∧
      BalanceAt 1 α (fun x => Q (3 * x) / 54) (fun x => M (3 * x) / 324)
        (fun x => B (3 * x) / 648) 4 := by
  intro Q M B α
  have hs : √(81 : ℝ) = 9 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hm : 0 < M 12 := by norm_num [M, Q, hs]
  have hr : 0 < √(π * M 12) := sqrt_pos.mpr (mul_pos pi_pos hm)
  refine ⟨div_pos (by norm_num) hr, by norm_num [Q], by norm_num [M, Q, hs],
    by norm_num [B], ?_⟩
  have hq : HasDerivAt Q (72 / 25) 12 := hasDerivAt_const_mul _
  have hd : HasDerivAt (fun z : ℝ => √(225 - z ^ 2)) (-4 / 3) 12 := by
    refine (((hasDerivAt_pow 2 (12 : ℝ)).const_sub 225).sqrt (by norm_num)).congr_deriv ?_
    norm_num [hs]
  have hp : BalanceAt 2 α Q M B 12 := by
    refine ⟨by norm_num [Q], hm, hq.congr_deriv ?_, (hq.mul hd).congr_deriv ?_,
      (((hasDerivAt_pow 2 (12 : ℝ)).const_mul (144 / 25)).const_sub 648).congr_deriv ?_⟩
    · unfold α
      rw [mul_assoc, div_mul_cancel₀ _ hr.ne']
      norm_num
    · norm_num [M, Q, B, hs]
    · norm_num [Q]
  have hy : BalanceAt 2 α Q M B (lengthScale 2 648 * 4) := by
    rwa [example_length, show (3 : ℝ) * 4 = 12 by norm_num]
  simpa only [example_length, show (2 : ℝ) * 3 ^ 3 = 54 by norm_num,
    show (2 : ℝ) ^ 2 * 3 ^ 4 = 324 by norm_num] using hy.normalize (by norm_num) (by norm_num)

/-! ## B. Normalization of a rising branch -/

example {α H : ℝ} {Q M B : ℝ → ℝ} (h : IsRisingBranch 2 648 α H Q M B) :
    IsRisingBranch 1 1 α (H / 3) (fun x => Q (3 * x) / 54)
      (fun x => M (3 * x) / 324) (fun x => B (3 * x) / 648) ∧ H = H / 3 * 3 := by
  simpa only [example_length, show (2 : ℝ) * 3 ^ 3 = 54 by norm_num,
    show (2 : ℝ) ^ 2 * 3 ^ 4 = 324 by norm_num] using h.normalize
