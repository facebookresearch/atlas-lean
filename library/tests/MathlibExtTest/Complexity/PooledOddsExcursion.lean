/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PooledOddsExcursion
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let R := fun z : ℝ => (1+z)*(2+2*z)/((1/3+3*z)*(3+z/3))
    R 0=2 ∧ R 1=18/25 ∧ ∀ z>0,R 1≤R z ∧ (R z=R 1 ↔ z=1) := by
  intro R
  have h := pooled_odds_excursion 1 (1/3) 3 2 1 3 (1/3) 2 2 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨by norm_num [R],by norm_num [R],fun z pz => ?_⟩
  have v := (h.2.2.2.2.2.2.2 z pz).2
  norm_num [R,div_eq_mul_inv,mul_comm,mul_left_comm] at v ⊢; exact v
