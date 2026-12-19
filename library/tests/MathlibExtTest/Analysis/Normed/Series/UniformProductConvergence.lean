/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.Series.UniformProductConvergence

/-!
# Tests for uniformly absolutely convergent products

The factors `g 1 = -1` and `g j = 0` for `j ≠ 1` satisfy the hypothesis of
`exists_tendstoUniformlyOn_prod_one_add` on all of `ℂ`, and the uniform limit of their products
is the zero function: the limit may vanish.
-/

open Filter Topology

/-- The factors `g 1 = -1` and `g j = 0` for `j ≠ 1`, as functions on `ℂ`. -/
private def g₀ : ℕ → ℂ → ℂ := fun j _ => if j = 1 then -1 else 0

private theorem prod_one_add_norm_g₀ {N : ℕ} (hN : 1 ≤ N) (x : ℂ) :
    ∏ j ∈ Finset.Icc 1 N, (1 + ‖g₀ j x‖) = 2 := by
  rw [Finset.prod_eq_single_of_mem 1 (Finset.mem_Icc.2 ⟨le_rfl, hN⟩)
    fun j _ hj => by simp [g₀, hj]]
  norm_num [g₀]

private theorem prod_one_add_g₀ {N : ℕ} (hN : 1 ≤ N) (x : ℂ) :
    ∏ j ∈ Finset.Icc 1 N, (1 + g₀ j x) = 0 :=
  Finset.prod_eq_zero (Finset.mem_Icc.2 ⟨le_rfl, hN⟩) (by simp [g₀])

/-- The partial products of `1 + ‖g₀ j‖` converge uniformly on `ℂ`, to the constant `2`. -/
private theorem tendstoUniformlyOn_prod_one_add_norm_g₀ :
    TendstoUniformlyOn (fun N x => ∏ j ∈ Finset.Icc 1 N, (1 + ‖g₀ j x‖)) (fun _ => 2) atTop
      Set.univ :=
  (tendsto_const_nhds.tendstoUniformlyOn_const Set.univ).congr
    ((eventually_ge_atTop 1).mono fun _ hN x _ => (prod_one_add_norm_g₀ hN x).symm)

-- The theorem gives a uniform limit of the partial products of `1 + g₀ j` on `ℂ` ...
example : ∃ F : ℂ → ℂ,
    TendstoUniformlyOn (fun N x => ∏ j ∈ Finset.Icc 1 N, (1 + g₀ j x)) F atTop Set.univ :=
  exists_tendstoUniformlyOn_prod_one_add tendstoUniformlyOn_prod_one_add_norm_g₀

-- ... and every such limit is the zero function.
example {F : ℂ → ℂ}
    (hF : TendstoUniformlyOn (fun N x => ∏ j ∈ Finset.Icc 1 N, (1 + g₀ j x)) F atTop Set.univ) :
    F = 0 := by
  funext x
  refine tendsto_nhds_unique (hF.tendsto_at (Set.mem_univ x)) (tendsto_const_nhds.congr' ?_)
  exact (eventually_ge_atTop 1).mono fun _ hN => (prod_one_add_g₀ hN x).symm

-- The same in supremum errors.
example : ∃ F : ℂ → ℂ, Tendsto
    (fun N => supNormOn ((fun x => ∏ j ∈ Finset.Icc 1 N, (1 + g₀ j x)) - F) Set.univ) atTop
      (𝓝 0) :=
  exists_tendsto_supNormOn_prod_one_add_sub
    (UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub.1
      tendstoUniformlyOn_prod_one_add_norm_g₀)
