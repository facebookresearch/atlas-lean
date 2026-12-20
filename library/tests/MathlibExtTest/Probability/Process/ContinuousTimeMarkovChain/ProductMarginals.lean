/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ProductMarginals
import Mathlib.Tactic.NormNum

/-! # A stationary joint law need not split into a product -/

@[expose] public section

open Matrix ProbabilityTheory
open scoped Kronecker

private noncomputable def correlated (ij : Bool × Bool) : ℝ := if ij.1 = ij.2 then 1 / 2 else 0

example : (∑ s, correlated s) = 1 ∧
    correlated (true, true) ≠ (∑ j, correlated (true, j)) * ∑ i, correlated (i, true) := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, correlated]

-- Both components are absorbing. The correlated law is stationary and its marginal is a law.
example : (∀ i : Bool, 0 ≤ ∑ j, correlated (i, j)) ∧
    (∑ i : Bool, ∑ j, correlated (i, j)) = 1 ∧
    (fun i : Bool => ∑ j, correlated (i, j)) ᵥ* (0 : Matrix Bool Bool ℝ) = 0 := by
  have hQ : IsRateMatrix (0 : Matrix Bool Bool ℝ) := ⟨fun {_ _} _ => le_rfl, fun _ => by simp⟩
  exact (stationary_marginals_kroneckerSum hQ hQ
    (p := correlated) (fun _ => by unfold correlated; split <;> norm_num)
    (by norm_num [Fintype.sum_prod_type, Fintype.sum_bool, correlated]) (by simp)).1
