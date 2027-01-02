/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FiveToneSurvivorBalance
import Mathlib.Tactic

open InformationTheory Finset

-- No single tone dominates the total noise, but the nonadjacent pair at 2 and 4 does.
-- The flat allocation is therefore strictly improvable while all five products hold.
example : let A : Fin 5 → ℝ := ![1,1,4,1,4]
    ∃ x : Fin 5 → ℝ,(∀ i,1≤x i) ∧ (∀ i,4≤x i*x (i+1)) ∧
      (∑ i,A i*(x i-1))<∑ i,A i*(2-1) := by
  intro A
  have e := five_tone_survivor_balance A (by intro i; fin_cases i <;> norm_num [A]) 2 (by norm_num)
  by_contra! bad
  have z := e.mp (by intro x hx; apply bad x hx.1; convert hx.2 using 1; norm_num) 0
  norm_num [A] at z
