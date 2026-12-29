/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Decision.SecondOpinion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for a second opinion that may copy the first

* At even odds, $\pi = 1/2$, a second opinion of accuracy $3/4$ that is never a copy of the first
  ($\rho = 0$) is worth $0$.
* With $\pi = 3/4$ and $q = 2/3$: worth $1/36$ for $\rho = 0$, $1/60$ for $\rho = 1/10$, and $0$
  for every $\rho$ with $1/4 \le \rho \le 1$.
* With $\pi = 3/4$, $q = 4/5$ and $\rho = 1/3$: worth $4/75$.
* A second opinion that is always a copy of the first ($\rho = 1$) is worth $0$ for
  $1/2 \le \pi \le 1$ and $1/2 \le q \le 1$.

The third example assumes $1/4 \le \rho \le 1$, and the last example assumes
$1/2 \le \pi \le 1$ and $1/2 \le q \le 1$; every other example assumes nothing.
-/

namespace MathlibExtTest.Probability.Decision.SecondOpinion

open MathlibExt.Probability.Decision.SecondOpinion

/-- At even odds a second opinion of accuracy $3/4$ that is never a copy of the first ($\rho = 0$)
is worth $0$. -/
example : secondOpinionValue (1 / 2) (3 / 4) 0 = 0 := by
  rw [secondOpinionValue_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num)]
  norm_num

/-- With $\pi = 3/4$ and $q = 2/3$ the second opinion is worth $1/36$ for $\rho = 0$ and $1/60$ for
$\rho = 1/10$. -/
example : secondOpinionValue (3 / 4) (2 / 3) 0 = 1 / 36 ∧
    secondOpinionValue (3 / 4) (2 / 3) (1 / 10) = 1 / 60 := by
  rw [secondOpinionValue_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num),
    secondOpinionValue_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
  norm_num

/-- With $\pi = 3/4$ and $q = 2/3$ the second opinion is worth nothing for $1/4 \le \rho \le 1$. -/
example {ρ : ℝ} (h1 : 1 / 4 ≤ ρ) (h2 : ρ ≤ 1) : secondOpinionValue (3 / 4) (2 / 3) ρ = 0 := by
  rw [secondOpinionValue_eq_zero_iff_of_lt (by norm_num) (by norm_num) (by norm_num) (by linarith)
    h2]
  norm_num
  linarith

/-- With $\pi = 3/4$, $q = 4/5$ and $\rho = 1/3$ the second opinion is worth $4/75$. -/
example : secondOpinionValue (3 / 4) (4 / 5) (1 / 3) = 4 / 75 := by
  rw [secondOpinionValue_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- A second opinion that is always a copy of the first is worth nothing for $1/2 \le \pi \le 1$ and
$1/2 \le q \le 1$. -/
example {π q : ℝ} (hπ : 1 / 2 ≤ π) (hπ1 : π ≤ 1) (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) :
    secondOpinionValue π q 1 = 0 := by
  rw [secondOpinionValue_eq_zero_iff hπ hπ1 hq hq1 zero_le_one le_rfl]
  simp

end MathlibExtTest.Probability.Decision.SecondOpinion
