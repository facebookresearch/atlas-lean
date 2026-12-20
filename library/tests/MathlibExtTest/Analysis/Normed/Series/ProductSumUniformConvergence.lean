/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.Series.ProductSumUniformConvergence

/-!
# Tests for the uniform convergence tests for products

For the factors `g 1 = -1` and `g n = 0` for `n ≠ 1` on `ℂ`, the partial sums of `‖g n‖` equal `1`
and the partial products of `1 + ‖g n‖` equal `2` from `N = 1` on, so both directions of
`tendstoUniformlyOn_sum_norm_and_prod_one_add_norm` apply.
-/

open Filter Topology

/-- The factors `g 1 = -1` and `g n = 0` for `n ≠ 1`, as functions on `ℂ`. -/
private def g₀ : ℕ → ℂ → ℂ := fun n _ => if n = 1 then -1 else 0

private theorem sum_norm_g₀ {N : ℕ} (hN : 1 ≤ N) (x : ℂ) :
    ∑ n ∈ Finset.Icc 1 N, ‖g₀ n x‖ = 1 := by
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.2 ⟨le_rfl, hN⟩)
    fun n _ hn => by simp [g₀, hn]]
  simp [g₀]

private theorem prod_one_add_norm_g₀ {N : ℕ} (hN : 1 ≤ N) (x : ℂ) :
    ∏ n ∈ Finset.Icc 1 N, (1 + ‖g₀ n x‖) = 2 := by
  rw [Finset.prod_eq_single_of_mem 1 (Finset.mem_Icc.2 ⟨le_rfl, hN⟩)
    fun n _ hn => by simp [g₀, hn]]
  norm_num [g₀]

/-- The partial products of `1 + ‖g₀ n‖` converge uniformly on `ℂ`, to the constant `2`. -/
private theorem tendstoUniformlyOn_prod_g₀ :
    TendstoUniformlyOn (fun N x => ∏ n ∈ Finset.Icc 1 N, (1 + ‖g₀ n x‖)) (fun _ => 2) atTop
      Set.univ :=
  (tendsto_const_nhds.tendstoUniformlyOn_const Set.univ).congr
    ((eventually_ge_atTop 1).mono fun _ hN x _ => (prod_one_add_norm_g₀ hN x).symm)

/-- The partial sums of `‖g₀ n‖` converge uniformly on `ℂ`, to the constant `1`. -/
private theorem tendstoUniformlyOn_sum_g₀ :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.Icc 1 N, ‖g₀ n x‖) (fun _ => 1) atTop
      Set.univ :=
  (tendsto_const_nhds.tendstoUniformlyOn_const Set.univ).congr
    ((eventually_ge_atTop 1).mono fun _ hN x _ => (sum_norm_g₀ hN x).symm)

-- The first test: uniform convergence of the products gives that of the sums.
example : ∃ L : ℂ → ℝ,
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.Icc 1 N, ‖g₀ n x‖) L atTop Set.univ :=
  tendstoUniformlyOn_sum_norm_and_prod_one_add_norm.1 ⟨_, tendstoUniformlyOn_prod_g₀⟩

-- The second test: the sums converge uniformly to the bounded constant `1`.
example : ∃ Q : ℂ → ℝ,
    TendstoUniformlyOn (fun N x => ∏ n ∈ Finset.Icc 1 N, (1 + ‖g₀ n x‖)) Q atTop Set.univ :=
  tendstoUniformlyOn_sum_norm_and_prod_one_add_norm.2 _ tendstoUniformlyOn_sum_g₀
    ⟨1, by rintro _ ⟨x, _, rfl⟩; exact le_rfl⟩

-- The second test in supremum errors: the constant `1` has finite supremum norm.
example : ∃ Q : ℂ → ℝ, Tendsto
    (fun N => supNormOn ((fun x => ∏ n ∈ Finset.Icc 1 N, (1 + ‖g₀ n x‖)) - Q) Set.univ) atTop
      (𝓝 0) := by
  refine tendsto_supNormOn_sum_norm_and_prod_one_add_norm.2 (fun _ => 1)
    (UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub.1
      tendstoUniformlyOn_sum_g₀) ?_
  refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun x => ?_)
  simp
