/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CompetitionConsistentDelayedLogistic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tests for the competition-consistent delayed logistic equation

Independent computations for `γ = 2 e²` and `μ = κ = τ = 1`: the threshold is `R₀ = 2 e`, `1` is
a positive equilibrium, and the constant function `1` solves the equation with the constant
history `1`. Clients apply the theorem: every solution from a positive history converges to `1`,
and for `γ = 1/2` every solution from a nonnegative history tends to `0`.
-/

open Set Filter
open scoped Topology
open WantedExt.Biology.CompetitionConsistentDelayedLogisticWanted

namespace DomainsTest.Biology.Dynamics.CompetitionConsistentDelayedLogistic

-- The threshold for `γ = 2 e²` and `μ = τ = 1` is `2 e`.
example : reproductionNumber (2 * Real.exp 2) 1 1 = 2 * Real.exp 1 := by
  rw [reproductionNumber, div_one, mul_assoc, ← Real.exp_add]
  norm_num

-- `1` is a positive equilibrium for `γ = 2 e²` and `μ = κ = τ = 1`.
example : IsPositiveEquilibrium (2 * Real.exp 2) 1 1 1 1 := by
  refine ⟨one_pos, ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  norm_num

-- The constant function `1` is a solution with the constant history `1`.
example : IsSolution (2 * Real.exp 2) 1 1 1 (fun _ => 1) (fun _ => 1) := by
  refine ⟨fun _ _ => rfl, continuousOn_const, fun t _ => ?_⟩
  have h : ∫ v in (t - 1)..t, (fun _ : ℝ => (1 : ℝ)) v = 1 := by simp
  rw [h]
  convert hasDerivWithinAt_const t (Ici t) (1 : ℝ) using 1
  rw [mul_one, mul_assoc, ← Real.exp_add]
  norm_num

-- A client: for `γ = 2 e²` and `μ = κ = τ = 1`, every solution from a positive history converges
-- to `1`.
example (φ x : ℝ → ℝ) (hφ : PositiveHistory 1 φ) (hx : IsSolution (2 * Real.exp 2) 1 1 1 φ x) :
    Tendsto x atTop (𝓝 1) := by
  obtain ⟨-, -, -, -, h5, -, -, -⟩ :=
    global_threshold_dynamics (2 * Real.exp 2) 1 1 1 (by positivity) one_pos one_pos one_pos
  have hR : 1 < reproductionNumber (2 * Real.exp 2) 1 1 := by
    rw [reproductionNumber, div_one, mul_assoc, ← Real.exp_add]
    have := Real.add_one_le_exp (2 + -1 * 1 : ℝ)
    nlinarith
  obtain ⟨c, -, huniq, -, hattr⟩ := h5 hR
  have h1 : (1 : ℝ) = c := huniq 1 ⟨one_pos, by rw [mul_assoc, ← Real.exp_add]; norm_num⟩
  rw [h1]
  exact hattr φ x hφ hx

-- A client: for `γ = 1/2` and `μ = κ = τ = 1`, every solution from a nonnegative history tends
-- to `0`.
example (φ x : ℝ → ℝ) (hφ : NonnegativeHistory 1 φ) (hx : IsSolution (1 / 2) 1 1 1 φ x) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨-, -, h3, -⟩ :=
    global_threshold_dynamics (1 / 2) 1 1 1 (by norm_num) one_pos one_pos one_pos
  refine h3 ?_ φ x hφ hx
  rw [reproductionNumber, div_one]
  calc 1 / 2 * Real.exp (-1 * 1) ≤ 1 / 2 * 1 := by
        gcongr
        exact Real.exp_le_one_iff.2 (by norm_num)
    _ ≤ 1 := by norm_num

end DomainsTest.Biology.Dynamics.CompetitionConsistentDelayedLogistic
