/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.Algebra.LogarithmicCommutator

open NormedSpace Filter Topology

-- Commuting real generators have zero antisymmetrized logarithmic rate.
example (a b : ℝ) : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ •
    (log (exp (t • a) * exp (t • b)) - log (exp (t • b) * exp (t • a))))
    (𝓝[>] 0) (𝓝 0) := by
  simpa [mul_comm a b] using tendsto_inv_sq_smul_log_exp_swap a b

-- The identity idempotent recovers the scalar Mercator expansion at one half.
example : HasSum (fun n : ℕ => ((-1) ^ (n + 1) / n : ℝ) • ((1 / 2 : ℝ) - 1) ^ n)
    (Real.log (1 / 2)) := by
  simpa using hasSum_log_on_idempotent (A := ℝ) (e := 1) IsIdempotentElem.one
    (d := 1 / 2) (by norm_num)
