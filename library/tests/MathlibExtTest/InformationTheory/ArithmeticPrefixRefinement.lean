/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ArithmeticPrefixRefinement

open InformationTheory Finset

-- The second prefix gives its first extension three quarters of its mass.
example := by
  let p : Fin 2 → ℝ := ![1/2,1/2]
  let q : Fin 2 → Fin 2 → ℝ := ![![1/4,3/4], ![3/4,1/4]]
  have h := arithmetic_prefix_refinement p q (by intro u; fin_cases u <;> norm_num [p])
    (by norm_num [p, Fin.sum_univ_succ])
    (by intro u x; fin_cases u <;> fin_cases x <;> norm_num [q])
    (by intro u; fin_cases u <;> norm_num [q, Fin.sum_univ_succ])
  have e : (∑ z : Fin 2 × Fin 2,
      if z.1 < 1 ∨ z.1 = 1 ∧ z.2 < 1 then p z.1 * q z.1 z.2 else 0) = 7 / 8 := by
    apply Eq.trans (h.1 1 1)
    norm_num [p,q,Fin.sum_univ_succ]
  exact e
