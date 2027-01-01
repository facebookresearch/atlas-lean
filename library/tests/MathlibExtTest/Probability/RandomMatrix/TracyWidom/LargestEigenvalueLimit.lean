/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMatrix.TracyWidom.LargestEigenvalueLimit

/-! # Tests for the Tracy–Widom limit of the largest eigenvalue of a Wishart matrix -/

open Filter MeasureTheory ProbabilityTheory Topology
open MathlibExt.Probability.TracyWidomWanted

-- Square matrices, the boundary case `γ = 1` of the hypothesis on the ratio.
example (q : ℝ → ℝ) (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (hq_airy : Tendsto (fun s => q s * (2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) *
      Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)))) atTop (𝓝 1)) (s : ℝ) :
    Tendsto (fun k : ℕ =>
      (Measure.pi fun _ : Fin (k + 1) × Fin (k + 1) => gaussianReal 0 1)
        {X | ((⨆ v : {v : EuclideanSpace ℝ (Fin (k + 1)) // ‖v‖ = 1},
              ∑ i, (∑ j, X (i, j) * v.1 j) ^ 2) -
            (Real.sqrt (((k + 1 : ℕ) : ℝ) - 1) + Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2) /
          ((Real.sqrt (((k + 1 : ℕ) : ℝ) - 1) + Real.sqrt ((k + 1 : ℕ) : ℝ)) *
            (1 / Real.sqrt (((k + 1 : ℕ) : ℝ) - 1) + 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ^
              (1 / 3 : ℝ)) ≤ s})
      atTop
      (𝓝 (ENNReal.ofReal
        (Real.exp (-(1 / 2) * ∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2))))) := by
  refine (johnstone_largest_eigenvalue_tracyWidom q hq hq_ode hq_airy (fun k => k + 1)
    (fun k => k + 1) (tendsto_add_atTop_nat 1) (tendsto_add_atTop_nat 1) 1 le_rfl ?_ s).2
  refine tendsto_const_nhds.congr fun k => ?_
  rw [div_self (by positivity)]

-- The zero solution of Painlevé II is excluded by the asymptotics at `+∞`.
example : ¬ Tendsto (fun s : ℝ => (0 : ℝ) * (2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) *
    Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)))) atTop (𝓝 1) := fun h =>
  zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr fun _ => (zero_mul _).symm) h)

/--
info: 'MathlibExt.Probability.TracyWidomWanted.johnstone_largest_eigenvalue_tracyWidom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms johnstone_largest_eigenvalue_tracyWidom
