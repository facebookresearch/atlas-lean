/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.ODE.ExplicitEulerStability

/-! # Tests for the scalar decay and explicit Euler comparison -/

open Filter Topology
open MathlibExt.Analysis.ODE.TimeStepping

private def iterate (h x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => iterate h x₀ n - h * 1 * iterate h x₀ n

-- The Euler family decays in the interior of the stability interval.
example : Tendsto (iterate 1 3) atTop (𝓝 0) := by
  obtain ⟨_, _, hstable, _, _⟩ :=
    scalarDecay_euler_vs_exact (a := 1) (h := 1) (by norm_num) (by norm_num)
      (iterate 1) (fun _ => rfl) (fun _ _ => rfl)
  exact (hstable.mpr (by norm_num)) 3

-- The critical step multiplies each nonzero initial state by alternating signs.
example : iterate 2 3 1 = -3 ∧ iterate 2 3 2 = 3 := by
  obtain ⟨_, _, _, halt, _⟩ :=
    scalarDecay_euler_vs_exact (a := 1) (h := 2) (by norm_num) (by norm_num)
      (iterate 2) (fun _ => rfl) (fun _ _ => rfl)
  have hh := halt (by norm_num) 3
  constructor
  · rw [hh 1]
    norm_num
  · rw [hh 2]
    norm_num

-- At the same supercritical time step, exact sampling still decays while Euler diverges.
example : Tendsto (fun n : ℕ => Real.exp (-(n * 3))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => |iterate 3 1 n|) atTop atTop := by
  obtain ⟨_, hexact, _, _, hdiv⟩ :=
    scalarDecay_euler_vs_exact (a := 1) (h := 3) (by norm_num) (by norm_num)
      (iterate 3) (fun _ => rfl) (fun _ _ => rfl)
  have hsolve (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-1 * Real.exp (-t)) t := by
    simpa [mul_neg, neg_one_mul] using (hasDerivAt_id t).neg.exp
  exact ⟨(hexact (fun t => Real.exp (-t)) hsolve).2.2.2, hdiv (by norm_num) 1 (by norm_num)⟩

-- The concrete recurrence has multiplier `-2` at the supercritical step.
example : iterate 3 1 3 = -8 := by norm_num [iterate]
