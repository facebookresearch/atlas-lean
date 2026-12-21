/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Gamma.FactorialTetration

open Filter MetaMathlibExt Topology

-- At the first positive height and the smallest allowed starting value, the base is exactly 6.
example : ∃ b : ℕ → ℝ, b 1 = 6 ∧ Real.exp (1 / Real.exp 1) < b 1 ∧
    ∃ L ≤ (6 : ℝ), Tendsto b atTop (𝓝 L) := by
  obtain ⟨b, hb, hlim⟩ := exists_iterate_factorial_eq_tetration (k := 3) le_rfl
  obtain ⟨hbase, heq⟩ := hb 1 le_rfl
  have hfac : Nat.factorial 3 = 6 := by decide
  refine ⟨b, ?_, hbase, by simpa only [hfac, Nat.cast_ofNat] using hlim⟩
  simpa only [Function.iterate_one, Real.rpow_one, hfac, Nat.cast_ofNat] using heq.symm

-- At height zero the tower is 1, but the factorial iterate is still the starting value.
example (a : ℝ) : ((Nat.factorial^[0] 3 : ℕ) : ℝ) ≠ (fun x : ℝ => a ^ x)^[0] 1 := by
  norm_num
