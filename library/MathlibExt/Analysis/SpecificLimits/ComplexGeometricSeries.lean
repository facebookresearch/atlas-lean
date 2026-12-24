/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform convergence of the complex geometric series

The geometric partial sums converge uniformly on every closed disc centred at zero
of radius less than one.
-/

public section

open Filter Metric

/-- **Uniform convergence of the complex geometric series on closed subdiscs.**
For $0 \le \rho < 1$, the polynomials $\sum_{j=0}^{n} z^j$ converge uniformly to
$1/(1-z)$ on the closed disc $|z| \le \rho$ in $\mathbb C$.

Source: [George Cain, *Complex Analysis*
(§8.3, pp. 8.5–8.6)][cainComplexAnalysis] (not read; unverified). -/
theorem Complex.tendstoUniformlyOn_geom_sum_closedBall {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) :
    TendstoUniformlyOn (fun n z ↦ ∑ j ∈ Finset.range (n + 1), z ^ j)
      (fun z ↦ 1 / (1 - z)) atTop (closedBall (0 : ℂ) ρ) := by
  have hbound : ∀ j : ℕ, ∀ z ∈ closedBall (0 : ℂ) ρ, ‖z ^ j‖ ≤ ρ ^ j := by
    intro j z hz
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) j
  have h := tendstoUniformlyOn_tsum_nat (f := fun j (z : ℂ) ↦ z ^ j)
    (summable_geometric_of_lt_one hρ₀ hρ) hbound
  refine TendstoUniformlyOn.congr_right (f := fun z ↦ ∑' j : ℕ, z ^ j) ?_ ?_
  · exact fun u hu ↦ (tendsto_add_atTop_nat 1).eventually (h u hu)
  · intro z hz
    simpa only [one_div] using
      tsum_geometric_of_norm_lt_one ((mem_closedBall_zero_iff.mp hz).trans_lt hρ)
