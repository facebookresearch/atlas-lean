/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DistinctSubsetSumVariance

example : (2 : ℝ)^({1} : Finset ℕ).card < 4*(1:ℕ)*Real.sqrt ({1} : Finset ℕ).card := by
  apply Finset.erdos_moser_distinct_subset_sum_bound _ (by simp) (by simp)
  intro x hx y hy h
  simp only [Finset.mem_coe, Finset.mem_powerset] at hx hy
  rcases Finset.subset_singleton_iff.mp hx with rfl|rfl <;>
    rcases Finset.subset_singleton_iff.mp hy with rfl|rfl <;> simp_all
