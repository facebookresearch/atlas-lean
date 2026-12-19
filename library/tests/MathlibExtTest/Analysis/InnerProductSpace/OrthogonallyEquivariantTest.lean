/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.Basic
import MathlibExt.Analysis.InnerProductSpace.OrthogonallyEquivariant

open scoped BigOperators

-- Evaluation works even with an infinite index type.
private theorem eval_mem_span (i : ℕ) (v : ℕ → ℝ) : v i ∈ Submodule.span ℝ (Set.range v) := by
  have h : OrthogonallyEquivariant (fun w : ℕ → ℝ => w i) := by
    intro Q w
    rfl
  exact h.mem_span v

private theorem sum_mem_span (v : Fin 2 → ℝ) : (∑ i, v i) ∈ Submodule.span ℝ (Set.range v) := by
  have h : OrthogonallyEquivariant (fun w : Fin 2 → ℝ => ∑ i, w i) := by
    intro Q w
    exact (map_sum Q.toLinearEquiv w Finset.univ).symm
  exact h.mem_span v

-- Negation witnesses failure of equivariance for the constant 1, even on zero input.
private theorem constant_counterexample :
    ¬ OrthogonallyEquivariant (fun _ : Fin 2 → ℝ => (1 : ℝ)) ∧
      (1 : ℝ) ∉ Submodule.span ℝ (Set.range (fun _ : Fin 2 => (0 : ℝ))) := by
  constructor
  · intro h
    have hneg : (1 : ℝ) = -1 := h (LinearIsometryEquiv.neg ℝ) 0
    exact (ne_of_gt (neg_lt_self zero_lt_one)) hneg
  · rw [Set.range_const, Submodule.span_zero_singleton, Submodule.mem_bot]
    exact one_ne_zero
