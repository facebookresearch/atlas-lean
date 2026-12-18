/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.ShapiroTauberian

open Filter Finset Asymptotics Real

-- A single nonzero term cannot produce the required floor-sum asymptotics: the positive
-- lower bound for the unweighted sum would eventually exceed its total mass.
example : ¬ ((fun x : ℝ ↦
    (∑ n ∈ Icc 1 ⌊x⌋₊, (if n = 1 then (1 : ℝ) else 0) * ⌊x / n⌋₊) - x * log x) =O[atTop] id) := by
  intro h
  obtain ⟨c, hc, hl⟩ := (Shapiro.tauberian (fun n ↦ if n = 1 then 1 else 0)
    (fun n _ ↦ by split_ifs <;> norm_num) h).2.2
  have hx : c⁻¹ ≤ 2 / c := by rw [← one_div]; gcongr; norm_num
  have h' := hl (2 / c) hx
  rw [show c * (2 / c) = 2 by field_simp] at h'
  simp [Finset.sum_ite_eq'] at h'
  split_ifs at h' <;> norm_num at h'
