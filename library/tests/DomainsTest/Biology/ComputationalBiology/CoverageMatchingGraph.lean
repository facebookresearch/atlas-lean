/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CoverageMatchingGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for the edge weights of the coverage matching graph
-/

open Domains.Biology.ComputationalBiology.CoverageMatchingGraph ProbabilityTheory
open scoped unitInterval

/-- `Real.log (1 / 2)` is nonzero, so the weights of a balanced pair are nonzero. -/
private lemma log_half_ne_zero : Real.log (1 / 2) ≠ 0 := by
  rw [one_div, Real.log_inv]
  exact neg_ne_zero.2 (Real.log_pos one_lt_two).ne'

/-- A balanced pair, with coverages `(10, 10)` at `sᵢ` and `(7, 7)` at `sⱼ`, is retained at the
threshold `1` with the weights `1 / 4`: every proportion is `1 / 2`, so the four weights are equal,
`W_cis = W_trans = 1 / 2`, and their ratio `1` is at most `1`. -/
example : edgeWeights 1 ![10, 10] ![7, 7] = some fun _ _ ↦ 1 / 4 := by
  have h := log_half_ne_zero
  simp only [edgeWeights, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num
  funext x y
  fin_cases x <;> fin_cases y <;> norm_num <;> field_simp <;> ring

/-- The same balanced pair at the threshold `2 / 5`: the ratio `1` of the support of the two
relative phases exceeds it, so the edges are removed. -/
example : edgeWeights (2 / 5) ![10, 10] ![7, 7] = none := by
  simp only [edgeWeights, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Non-vacuity of clause 2 of `edgeWeights_spec`: the balanced pair has positive coverages, and
its retained weights `1 / 4` sum to `1`. -/
example : ∑ x : Fin 2, ∑ y : Fin 2, (fun _ _ ↦ (1 / 4 : ℝ)) x y = 1 := by
  have h := log_half_ne_zero
  refine (edgeWeights_spec ![10, 10] ![7, 7] (fun x ↦ by fin_cases x <;> simp)).2
    (fun y ↦ by fin_cases y <;> simp) 1 _ ?_
  simp only [edgeWeights, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num
  funext x y
  fin_cases x <;> fin_cases y <;> norm_num <;> field_simp <;> ring

/-- The positive coverages are needed in clause 2: with no reads at either SNP every proportion
and every weight is `0`, the ratio `0 / 0 = 0` is at most `1`, so the edges are retained with the
weights `0`, which sum to `0`, not `1`. -/
example : edgeWeights 1 ![0, 0] ![0, 0] = some 0 ∧
    ∑ x : Fin 2, ∑ y : Fin 2, (0 : Fin 2 → Fin 2 → ℝ) x y = 0 := by
  refine ⟨?_, by simp⟩
  simp only [edgeWeights, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num
  rfl

/-- Non-vacuity of clause 1 of `edgeWeights_spec`: with coverages `(3, 1)` at `sᵢ`, so that
`pᵢᵃ = 3 / 4`, and `(2, 1)` at `sⱼ`, the logarithm of the probability `3 (3 / 4)² (1 / 4)` that
`Bin(3, 3 / 4)` gives `2` is `log 3 + 2 log (3 / 4) + log (1 / 4)`. -/
example (p : I) (hp : (p : ℝ) = 3 / 4) :
    Real.log (Bin(3, p).real {2}) = Real.log 3 + (2 * Real.log (3 / 4) + Real.log (1 / 4)) := by
  have := (edgeWeights_spec ![3, 1] ![2, 1] (fun x ↦ by fin_cases x <;> simp)).1 p
    (by norm_num [hp])
  norm_num at this
  exact this
