/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SPerfectZeroMulSucc

open MetaMathlibExt

private theorem isSPerfect_zero_two_twentyOne : IsSPerfect {0, 2} 21 := by
  refine ⟨by decide, fun _ => 2, fun _ _ => by simp, by decide⟩

-- The proper divisor 9 of 63 is new but receives weight zero.
example : IsSPerfect {0, 2} 63 := by
  refine ⟨by decide, fun d => if d = 9 then 0 else 2, ?_, by decide⟩
  intro d _
  by_cases h : d = 9 <;> simp [h]

example : IsSPerfect {0, 2} 63 :=
  isSPerfect_zero_mul_succ 2 (by decide) 21 isSPerfect_zero_two_twentyOne

-- At m = 3 the seed is 52. Its divisors 4 and 13 receive weight 3; 2 and 26 receive 0.
example : IsSPerfect {0, 3} 52 := by
  refine ⟨by decide, fun d => if d = 4 ∨ d = 13 then 3 else 0, ?_, by decide⟩
  intro d _
  by_cases hd : d = 4 ∨ d = 13 <;> simp [hd]

-- The boundary weight m = 1 already yields positive examples above every natural bound.
example (b : ℕ) : ∃ n : ℕ, b < n ∧ IsSPerfect {0, 1} n := by
  have h := (setOf_isSPerfect_zero_infinite 1 (by decide)).exists_gt b
  obtain ⟨n, hn, hnb⟩ := h
  exact ⟨n, hnb, hn⟩
