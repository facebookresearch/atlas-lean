/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedMarginOddsTest
import Mathlib.Tactic

open Finset InformationTheory

-- With two subjects per group and two total successes, the top count has size 1/6.
-- Doubling the odds gives power 4/13, above every random test within that size budget.
example (g : Fin 3 → ℝ) (hg : ∀ i, g i ∈ Set.Icc 0 1) (size : g 0 + 4*g 1 + g 2 ≤ 1) :
    (g 0 + 8*g 1 + 4*g 2)/13 ≤ 4/13 := by
  have test := fixed_margin_odds_test 2 2 2 3 2 0 (by norm_num) (by norm_num)
    ⟨by norm_num,by norm_num⟩ 1
  have pos : 0 < ∑ i : Fin 3,
      (((2:ℕ).choose i.val : ℕ):ℝ) * ((2:ℕ).choose (2-i.val) : ℕ) * 2^i.val := by
    norm_num [Fin.sum_univ_three,Nat.choose]
  have top := (test pos).2
  have eval (f : Fin (2+1) → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  have le := top.2 ⟨g,hg,?_,rfl⟩
  · norm_num [eval,Nat.choose] at le
    linarith only [le]
  · norm_num [eval,Nat.choose]; linarith only [size]
