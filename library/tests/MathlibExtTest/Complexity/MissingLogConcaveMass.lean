/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MissingLogConcaveMass
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ∃ f : ℕ → ℝ,f 0=0 ∧ f 3=0 ∧ f 1-f 0≤1 ∧ -1≤f 3-f 2 ∧
    (∀ i j k : ℕ,i≤j → j≤k → k≤3 → ((k:ℝ)-j)*f i+((j:ℝ)-i)*f k≤((k:ℝ)-i)*f j) ∧
    Real.exp (f 1)+Real.exp (f 2)=1+Real.exp 1 := by
  have h := missing_log_concave_mass 1 0 0 1 (-1) (by norm_num) (by norm_num)
  obtain ⟨f,fit,val⟩ := (h.2.2.2 (1+Real.exp 1)).mpr (by
    norm_num [Finset.sum_range_succ,Set.mem_Icc]; linarith [Real.add_one_le_exp 1])
  refine ⟨f,fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1,fit.2.2.2.2,?_⟩
  simpa [Finset.sum_range_succ] using val
