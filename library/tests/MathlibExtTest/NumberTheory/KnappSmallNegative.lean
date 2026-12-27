/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KnappSmallNegative
import Mathlib.Tactic.NormNum

/-! # A negative-discriminant bound on two-sided Fibonacci orbits -/

open MetaMathlibExt

-- For `(a, b) = (1, 11)` the discriminant is `-109`, and `0 = 0 / 1` is good.
example : ∃ v ∈ fibonacciPairOrbit (0, 1), knappM 1 11 v.1 v.2 ^ 2 ≤ 109 := by
  obtain ⟨v, hv, h⟩ := knappM_small_of_neg 1 11 0 1 (by decide) (by decide) (by decide)
    (by simpa using isGibonacciGood_zero 1 11)
  exact ⟨v, hv, by norm_num at h; exact h⟩

-- The seed `(0, 1)` misses the bound (`M = 11`); the pair `(1, 0)` of its orbit, with second
-- coordinate `0`, meets it (`M = -10`).
example : knappM 1 11 0 1 = 11 ∧ (1, 0) ∈ fibonacciPairOrbit (0, 1) ∧ knappM 1 11 1 0 = -10 := by
  refine ⟨by norm_num [knappM], fibonacciPairOrbit_zero_one.2.2, by norm_num [knappM]⟩

-- The general form also takes initial pairs that Lemma 12 excludes: second coordinate `0`, ...
example : ∃ v ∈ fibonacciPairOrbit (1, 0), knappM 1 11 v.1 v.2 ^ 2 ≤ 109 := by
  obtain ⟨v, hv, h⟩ := knappM_small_of_neg_of_ne_zero 1 11 1 0 (by decide) (by decide)
  exact ⟨v, hv, by norm_num at h; exact h⟩

-- ... a pair that is not coprime, ...
example : ∃ v ∈ fibonacciPairOrbit (2, 4), knappM 1 11 v.1 v.2 ^ 2 ≤ 109 := by
  obtain ⟨v, hv, h⟩ := knappM_small_of_neg_of_ne_zero 1 11 2 4 (by decide) (by decide)
  exact ⟨v, hv, by norm_num at h; exact h⟩

-- ... and a fraction that is not good: the generating function of `(1, 11)` is `39 / 5` at `1 / 3`.
example : gibonacciGeneratingValue 1 11 (1 / 3) = 39 / 5 := by
  norm_num [gibonacciGeneratingValue]

example : ∃ v ∈ fibonacciPairOrbit (1, 3), knappM 1 11 v.1 v.2 ^ 2 ≤ 109 := by
  obtain ⟨v, hv, h⟩ := knappM_small_of_neg_of_ne_zero 1 11 1 3 (by decide) (by decide)
  exact ⟨v, hv, by norm_num at h; exact h⟩

-- In that orbit, the seed and its first backward step miss the bound and the second backward
-- step `(-1, 2)` meets it.
example : knappM 1 11 1 3 = 23 ∧ knappM 1 11 2 1 = -11 ∧ (-1, 2) ∈ fibonacciPairOrbit (1, 3) ∧
    knappM 1 11 (-1) 2 = 10 := by
  refine ⟨by norm_num [knappM], by norm_num [knappM], ⟨2, Or.inr rfl⟩, by norm_num [knappM]⟩
