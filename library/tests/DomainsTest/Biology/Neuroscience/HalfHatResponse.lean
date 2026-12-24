/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.HalfHatResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Regression tests for the half-hat response -/

namespace DomainsTest.Biology.Neuroscience.HalfHatResponse

open Domains.Biology.Neuroscience.HalfHatResponse
open Set

private noncomputable def e : HillParameters := ⟨4, 1, 1, by norm_num, by norm_num, by norm_num⟩
private noncomputable def i : HillParameters := ⟨1, 9, 1, by norm_num, by norm_num, by norm_num⟩

example : mitralOutput e i 1 = 19 / 10 := by
  rw [mitralOutput_eq_unitResponse e i (by norm_num) rfl rfl]
  norm_num [e, i, unitResponse]

example : turningInput 4 1 1 9 = 15 := by
  have h₄ : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₉ : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [turningInput, h₄, h₉]

example : StrictMonoOn (unitResponse 2 1 1 2) (Ioi 0) := by
  exact unitResponse_strictMono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

example : StrictMonoOn (unitResponse 1 (3 / 5) (1 / 100000) (3 / 200000)) (Ioi 0) := by
  exact unitResponse_strictMono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

example : (1 : ℝ) * (1 / 100000) < (3 / 5) * (1 / 10000) := by norm_num

-- Verify the page's peak example using exact rational endpoints.
example : turningInput 1 (3 / 5) (1 / 100000) (1 / 10000) ∈
    Ioo (52 / 1000000) (53 / 1000000) := by
  let e := Real.sqrt ((1 : ℝ) * (1 / 100000))
  let i := Real.sqrt ((3 / 5 : ℝ) * (1 / 10000))
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hi : 0 ≤ i := Real.sqrt_nonneg _
  have hden : 0 < i - e := sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have he2 : e ^ 2 = 1 / 100000 := by
    dsimp [e]
    rw [Real.sq_sqrt (by norm_num), one_mul]
  have hi2 : i ^ 2 = 3 / 50000 := by
    dsimp [i]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hlo : i * (52 / 1000000 + 1 / 100000) < e * (52 / 1000000 + 1 / 10000) := by
    rw [← sq_lt_sq₀ (mul_nonneg hi (by norm_num)) (mul_nonneg he (by norm_num)),
      mul_pow, mul_pow, hi2, he2]
    norm_num
  have hhi : e * (53 / 1000000 + 1 / 10000) < i * (53 / 1000000 + 1 / 100000) := by
    rw [← sq_lt_sq₀ (mul_nonneg he (by norm_num)) (mul_nonneg hi (by norm_num)),
      mul_pow, mul_pow, he2, hi2]
    norm_num
  change (52 / 1000000 : ℝ) < (e * (1 / 10000) - i * (1 / 100000)) / (i - e) ∧
    (e * (1 / 10000) - i * (1 / 100000)) / (i - e) < (53 / 1000000 : ℝ)
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

end DomainsTest.Biology.Neuroscience.HalfHatResponse
