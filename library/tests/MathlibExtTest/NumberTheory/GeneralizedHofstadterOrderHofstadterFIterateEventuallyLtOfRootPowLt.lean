/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt

/-!
# Tests for eventual order of iterated Hofstadter functions

These examples compare positive iterates of different Hofstadter functions in both directions,
compare different positive iterates of the same function, and compare with the identity iterate.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Corollary 16 (`jis-2026-26.3.3-cor-16`).
-/

open Filter Topology MetaMathlibExt

namespace MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt

private lemma golden_root :
    0 < (Real.sqrt 5 - 1) / 2 ∧ ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 - 1 = 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  constructor <;> nlinarith

example : ∀ᶠ n in atTop, hofstadterF 1 n < hofstadterF 2 n := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  exact hofstadterF_iterate_eventually_lt_of_root_pow_lt (by decide) (by decide) 1 1
    (α := 1 / 2) (by norm_num) golden_root (by norm_num only [pow_one]; nlinarith)

example : ∀ᶠ n in atTop, (hofstadterF 2)^[2] n < hofstadterF 1 n := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  exact hofstadterF_iterate_eventually_lt_of_root_pow_lt (by decide) (by decide) 2 1
    golden_root (α' := 1 / 2) (by norm_num) (by norm_num only [pow_one]; nlinarith)

example : ∀ᶠ n in atTop, (hofstadterF 2)^[3] n < (hofstadterF 2)^[2] n := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  have hlt : (Real.sqrt 5 - 1) / 2 < 1 := by nlinarith
  exact hofstadterF_iterate_eventually_lt_of_root_pow_lt (by decide) (by decide) 3 2
    golden_root golden_root (by nlinarith [sq_pos_of_pos golden_root.1])

example : ∀ᶠ n in atTop, (hofstadterF 2)^[2] n < n := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  simpa only [Function.iterate_zero_apply] using
    hofstadterF_iterate_eventually_lt_of_root_pow_lt (k' := 1) (by decide) (by decide) 2 0
      golden_root (α' := 1 / 2) (by norm_num) (by norm_num only [pow_zero]; nlinarith)

end MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt
