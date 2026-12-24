/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.AbsoluteProduct

/-!
# Tests for absolute convergence of complex products
-/

open Filter Topology

-- Both limits use ordered prefixes of the same length, starting at index one.
example (a : ℕ → ℂ) (L : ℂ) : Complex.HasAbsProdOneAdd a L ↔
    Tendsto (fun N => ∏ i ∈ Finset.range N, (1 + a (i + 1))) atTop (𝓝 L) ∧
      ∃ A : ℝ, Tendsto (fun N => ∏ i ∈ Finset.range N, (1 + ‖a (i + 1)‖)) atTop (𝓝 A) := by
  simp only [Complex.HasAbsProdOneAdd, Multipliable, HasProd,
    SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff, Function.comp_def]

-- A zero first factor gives complex limit zero but comparison limit two.
example : Complex.HasAbsProdOneAdd (fun n => if n = 1 then -1 else 0) 0 := by
  constructor
  · simpa [apply_ite] using hasProd_ite_eq (0 : ℕ) (0 : ℂ) (.conditional ℕ)
  · refine ⟨1 + 1, ?_⟩
    simpa [apply_ite] using hasProd_ite_eq (0 : ℕ) (1 + 1 : ℝ) (.conditional ℕ)
