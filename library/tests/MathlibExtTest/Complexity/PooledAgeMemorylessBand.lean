/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PooledAgeMemorylessBand
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Compare two actual laws on positive durations, not formal hazard vectors.
-- Mixing ages one and two fairly yields the same conditional retention at
-- dates zero and one, although the next-step retention at zero differs.
example :
    let a : Fin 4 → ℚ := ![4/7,3/28,9/28,0]
    let b : Fin 4 → ℚ := ![5/11,15/44,0,9/44]
    let S := fun (w : Fin 4 → ℚ) (n : ℕ) => ∑ i : Fin 4,if n < i.val+1 then w i else 0
    let R := fun w n => (S w (n+1)+S w (n+2))/(2*S w n)
    S a 0=1 ∧ S b 0=1 ∧ R a 0=3/8 ∧ R b 0=3/8 ∧ R a 1=3/8 ∧ R b 1=3/8 ∧
      S a 1=3/7 ∧ S b 1=6/11 := by norm_num [Fin.sum_univ_succ]
