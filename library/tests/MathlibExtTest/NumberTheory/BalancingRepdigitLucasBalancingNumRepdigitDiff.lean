/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BalancingRepdigitLucasBalancingNumRepdigitDiff

/-!
# Tests for `MetaMathlibExt.lucasBalancingNum_repdigitDiff`

Both values of the conclusion occur ($C_2 = 3 = 11 - 8$ and $C_3 = 17 = 22 - 5$), the theorem
rules out $C_4 = 99$ and $C_5 = 577$, and the hypothesis $k \ge 2$ cannot be dropped because
$C_1 = 1 = 2 - 1$.
-/

namespace MathlibExtTest.NumberTheory.BalancingRepdigitLucasBalancingNumRepdigitDiff

open MetaMathlibExt

/-- $C_2 = 3 = 11 - 8$ is a difference of two repdigits; the theorem gives the value $3$. -/
example : lucasBalancingNum 2 = 3 ∨ lucasBalancingNum 2 = 17 :=
  lucasBalancingNum_repdigitDiff 2 le_rfl
    ⟨11, 8, isRepdigit_eleven, isRepdigit_of_le 8 (by norm_num) (by norm_num), rfl⟩

/-- $C_3 = 17 = 22 - 5$ is a difference of two repdigits; the theorem gives the value $17$. -/
example : lucasBalancingNum 3 = 3 ∨ lucasBalancingNum 3 = 17 :=
  lucasBalancingNum_repdigitDiff 3 (by norm_num)
    ⟨22, 5, ⟨2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      isRepdigit_of_le 5 (by norm_num) (by norm_num), rfl⟩

/-- $C_4 = 99$ is not a difference of two repdigits. -/
example : ¬ IsRepdigitDiff 99 := by
  intro h
  have h4 : lucasBalancingNum 4 = 99 := rfl
  have := lucasBalancingNum_repdigitDiff 4 (by norm_num) (by rw [h4]; exact h)
  omega

/-- $C_5 = 577$ is not a difference of two repdigits. -/
example : ¬ IsRepdigitDiff 577 := by
  intro h
  have h5 : lucasBalancingNum 5 = 577 := rfl
  have := lucasBalancingNum_repdigitDiff 5 (by norm_num) (by rw [h5]; exact h)
  omega

/-- The hypothesis $k \ge 2$ is needed: $C_1 = 1 = 2 - 1$ is a difference of two repdigits. -/
example : ¬ ∀ k : ℕ, IsRepdigitDiff (lucasBalancingNum k).toNat →
    lucasBalancingNum k = 3 ∨ lucasBalancingNum k = 17 := by
  intro h
  have h1 : lucasBalancingNum 1 = 1 := rfl
  have := h 1 ⟨2, 1, isRepdigit_of_le 2 (by norm_num) (by norm_num),
    isRepdigit_of_le 1 le_rfl (by norm_num), by rw [h1]; rfl⟩
  omega

/-- A corollary: from index $2$ on, a Lucas-balancing number that is a difference of two
repdigits is at most $17$. -/
example (k : ℕ) (hk : 2 ≤ k) (h : IsRepdigitDiff (lucasBalancingNum k).toNat) :
    lucasBalancingNum k ≤ 17 := by
  rcases lucasBalancingNum_repdigitDiff k hk h with h' | h' <;> omega

end MathlibExtTest.NumberTheory.BalancingRepdigitLucasBalancingNumRepdigitDiff
