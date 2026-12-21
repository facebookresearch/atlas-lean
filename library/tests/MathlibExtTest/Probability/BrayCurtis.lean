/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BrayCurtis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Examples for Bray–Curtis dissimilarity -/

open MathlibExt.Probability

private def e₁ : Fin 2 → ℝ := ![1, 0]
private def e₂ : Fin 2 → ℝ := ![0, 1]
private def both : Fin 2 → ℝ := ![1, 1]

-- The zero-denominator convention includes double-zero inputs.
example : brayCurtis (fun _ : Fin 2 => 0) (fun _ => 0) = 0 := by
  simp

-- Disjoint positive supports attain one.
example : brayCurtis e₁ e₂ = 1 := by
  norm_num [brayCurtis, e₁, e₂, Fin.sum_univ_two]

-- Equal normalized compositions can still have positive Bray–Curtis if totals differ.
example : brayCurtis e₁ (fun i => 2 * e₁ i) = 1 / 3 := by
  norm_num [brayCurtis, e₁, Fin.sum_univ_two]

-- Common positive rescaling preserves a nontrivial dissimilarity.
example : brayCurtis (fun i => 2 * e₁ i) (fun i => 2 * both i) = 1 / 3 := by
  rw [brayCurtis_mul e₁ both (by norm_num : (0 : ℝ) < 2)]
  norm_num [brayCurtis, e₁, both, Fin.sum_univ_two]

-- Equal raw totals of two give the finite total variation of the normalized vectors.
example (x y : Fin 2 → ℝ) (hx : (∑ i, x i) = 2) (hy : (∑ i, y i) = 2) :
    brayCurtis x y = MarkovMixing.tvDist (fun i => x i / 2) (fun i => y i / 2) :=
  brayCurtis_eq_tvDist_of_sum_eq x y (by norm_num) hx hy

-- Bray–Curtis fails the triangle inequality even for nonnegative, nonzero vectors.
example : brayCurtis e₁ both + brayCurtis both e₂ < brayCurtis e₁ e₂ := by
  norm_num [brayCurtis, e₁, both, e₂, Fin.sum_univ_two]
