/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrefixRouletteCoinEfficiency
import Mathlib.Tactic

open InformationTheory Finset Real

-- With two iid fair flips and an independent budget of one or two, the budget must permit
-- the second probe with probability sqrt(1/2) to attain the sharp work–second-moment product.
example (q : ℝ) (qp : 0<q) (best : (1+(1/2)*q)*(1+(1/4)/q)=(1+(1/2)*sqrt (1/2))^2) :
    q=sqrt (1/2) := by
  let s := fun i : ℕ => if i=0 then (1:ℝ) else q
  have h := (prefix_roulette_coin_efficiency 2 (by decide) (1/2) (by norm_num)).2.2.2 s
    (by intro i _; dsimp only [s]; split_ifs <;> positivity) (by simp [s])
  have z := h.2.mp (by convert best using 1 <;> norm_num [s,sum_range_succ]) 1 (by decide)
  norm_num [s,sum_range_succ,Real.sqrt_div] at z ⊢
  simpa [show (Real.sqrt 2:ℝ)≠0 by positivity] using z
