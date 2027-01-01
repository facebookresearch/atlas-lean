/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.ConditionalBirthdayRepeatContinuation
public meta import CSLibExt.Algorithms.Lean.Probability.ConditionalBirthdayRepeatContinuation

import Mathlib.Tactic
open RepeatScale
example : again ((1/2 : ℝ) ::ₘ {1/2})=1/2 := by norm_num [again]
example : again ((1/4 : ℝ) ::ₘ {3/4})=7/10 := by norm_num [again]
example (k : ℕ) (h : 3≤k) : later ((1/2 : ℝ) ::ₘ {1/2}) k=later ((1/4 : ℝ) ::ₘ {3/4}) k := by
  have e (x y : ℝ) : ((x ::ₘ {y}) : Multiset ℝ).card<k := by simp; omega
  simp [later,Multiset.esymm_of_card_lt (e _ _)]
