/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SpuriousFeature
import Mathlib.Tactic.NormNum

/-!
# Tests for a spurious feature

* For $\rho = 19/20$, $q = 9/10$ and $Y$ a fair coin, the rule $S$ has training accuracy $19/20$
  and the rule $C$ has training accuracy $9/10$, less than that of $S$.
* When $S$ becomes a fair coin independent of $Y$ and $C$, with $C$ still equal to $Y$ with
  probability $9/10$ given $Y$, the rule $S$ has accuracy $1/2$ and the rule $C$ has accuracy
  $9/10$, whatever the law of $Y$.
* For $q = 9/10$, the rule $S$ has accuracy $0$ on the group $Y = 1$, $S = 0$, and the rule $C$
  has accuracy $9/10$ on every group.
* With $P(Y = 1) = 99/100$ instead of a fair coin, $\rho = 19/20$ and $q = 9/10$, the constant guess
  $1$ has training accuracy $99/100$, larger than the accuracy $19/20$ of $S$.

The examples assume the laws above (with any law of $Y$ in the second); every other hypothesis is
proved.
-/

namespace CSLibExtTest.MachineLearning.SpuriousFeature

open Cslib.MachineLearning.SpuriousFeature

/-- For $\rho = 19/20$, $q = 9/10$ and $Y$ a fair coin, the rule $S$ has training accuracy $19/20$
and the rule $C$ has training accuracy $9/10$, less than that of $S$. -/
example {P : Bool → Bool → Bool → ℝ}
    (hP : ∀ y s c, P y s c =
      1 / 2 * (if s = y then 19 / 20 else 1 - 19 / 20) * (if c = y then 9 / 10 else 1 - 9 / 10)) :
    (∑ y, ∑ s, ∑ c, if s = y then P y s c else 0) = 19 / 20 ∧
      (∑ y, ∑ s, ∑ c, if c = y then P y s c else 0) = 9 / 10 ∧
      (∑ y, ∑ s, ∑ c, if c = y then P y s c else 0) <
        ∑ y, ∑ s, ∑ c, if s = y then P y s c else 0 := by
  have hS : (∑ y, ∑ s, ∑ c, if s = y then P y s c else 0) = 19 / 20 := by
    simp [hP]
    norm_num
  have hC : (∑ y, ∑ s, ∑ c, if c = y then P y s c else 0) = 9 / 10 := by
    simp [hP]
    norm_num
  refine ⟨hS, hC, ?_⟩
  rw [hS, hC]
  norm_num

/-- When $S$ is a fair coin independent of $Y$ and $C$, and $C$ equals $Y$ with probability $9/10$
given $Y$, the rule $S$ has accuracy $1/2$ and the rule $C$ has accuracy $9/10$. -/
example {P : Bool → Bool → Bool → ℝ} {π : Bool → ℝ} (hπ : ∑ y, π y = 1)
    (hP : ∀ y s c, P y s c = π y * (1 / 2) * (if c = y then 9 / 10 else 1 - 9 / 10)) :
    (∑ y, ∑ s, ∑ c, if s = y then P y s c else 0) = 1 / 2 ∧
      (∑ y, ∑ s, ∑ c, if c = y then P y s c else 0) = 9 / 10 := by
  obtain ⟨hS, hC⟩ := accuracy_shift (σ := fun _ => 1 / 2) hπ (by simp) hP
  refine ⟨?_, hC⟩
  rw [hS, ← Finset.sum_mul, hπ, one_mul]

/-- For $q = 9/10$, the rule $S$ has accuracy $0$ on the group $Y = 1$, $S = 0$, and the rule $C$
has accuracy $9/10$ on every group. -/
example :
    (∑ c, if false = true then (if c = true then (9 / 10 : ℝ) else 1 - 9 / 10) else 0) = 0 ∧
      ∀ y : Bool, (∑ c, if c = y then (if c = y then (9 / 10 : ℝ) else 1 - 9 / 10) else 0) =
        9 / 10 := by
  obtain ⟨h0, hC, -⟩ := worst_group (q := 9 / 10) (by norm_num)
  exact ⟨h0 true false (by decide), hC⟩

/-- With $P(Y = 1) = 99/100$, $\rho = 19/20$ and $q = 9/10$, the constant guess $1$ has training
accuracy $99/100$, larger than the accuracy $19/20$ of $S$. -/
example {P : Bool → Bool → Bool → ℝ}
    (hP : ∀ y s c, P y s c = (if y then 99 / 100 else 1 / 100) *
      (if s = y then 19 / 20 else 1 - 19 / 20) * (if c = y then 9 / 10 else 1 - 9 / 10)) :
    (∑ y, ∑ s, ∑ c, if true = y then P y s c else 0) = 99 / 100 ∧
      (∑ y, ∑ s, ∑ c, if s = y then P y s c else 0) = 19 / 20 := by
  constructor
  · simp [hP]
    norm_num
  · simp [hP]
    norm_num

end CSLibExtTest.MachineLearning.SpuriousFeature
