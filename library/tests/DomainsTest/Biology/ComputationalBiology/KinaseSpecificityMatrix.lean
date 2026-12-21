/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.KinaseSpecificityMatrix
import Mathlib.Tactic.NormNum

/-!
# Tests for kinase motif specificity matrices
-/

open Domains.Biology.ComputationalBiology.KinaseSpecificityMatrix

/-! A densitometry matrix `P₀` over three residues and two positions, with the first two residues
randomized (`R₀ = {0, 1}`; residue `2` is fixed by design), so that both columns have randomized
total `4`, and a background `q₀` over the three residues. -/

local notation "P₀" => (!![1, 2; 3, 2; 8, 4] : Matrix (Fin 3) (Fin 2) ℝ)
local notation "R₀" => ({0, 1} : Finset (Fin 3))
local notation "q₀" => (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ)

/-- The peptide `(0, 1)` has entries `M 0 0 = 1 / 4` and `M 1 1 = 2 / 4`, and background
probability `(1 / 4) * (1 / 2)`, so its score is `(1 / 8) / (1 / 8) = 1`. -/
example : substrateScore P₀ R₀ q₀ ![0, 1] = 1 := by
  norm_num [substrateScore, Fin.prod_univ_two]

/-- The peptide `(1, 0)` has entries `M 1 0 = 3 / 4` and `M 0 1 = 2 / 4`, and background
probability `(1 / 2) * (1 / 4)`, so its score is `(3 / 8) / (1 / 8) = 3`. -/
example : substrateScore P₀ R₀ q₀ ![1, 0] = 3 := by
  norm_num [substrateScore, Fin.prod_univ_two]

/-- Non-vacuity of the column sums: both columns of `P₀` have nonzero randomized total, and the
specificity matrix of `P₀` sums to one over the randomized residues in each column. -/
example (j : Fin 2) : ∑ b ∈ R₀, P₀ b j / ∑ c ∈ R₀, P₀ c j = 1 := by
  refine (substrateScore_spec P₀ R₀ q₀ _ fun _ _ ↦ rfl).1 j ?_
  fin_cases j <;> norm_num

/-- Non-vacuity of the background and log-odds clauses: the peptide `(0, 1)` has nonzero
background probabilities and entries equal to them, so its score is `1`, and the logarithm of its
score is the sum of its per-position log-odds. -/
example : substrateScore P₀ R₀ q₀ ![0, 1] = 1 ∧ Real.log (substrateScore P₀ R₀ q₀ ![0, 1]) =
    ∑ j, Real.log (P₀ (![0, 1] j) j / (∑ b ∈ R₀, P₀ b j) / q₀ (![0, 1] j)) := by
  have hq : ∀ j, q₀ (![0, 1] j) ≠ 0 := by
    intro j; fin_cases j <;> norm_num
  have hMq : ∀ j, P₀ (![0, 1] j) j / ∑ b ∈ R₀, P₀ b j = q₀ (![0, 1] j) := by
    intro j; fin_cases j <;> norm_num
  obtain ⟨h₁, h₂⟩ := (substrateScore_spec P₀ R₀ q₀ _ fun _ _ ↦ rfl).2 ![0, 1] hq
  exact ⟨h₁ hMq, h₂ fun j ↦ (hMq j).trans_ne (hq j)⟩

/-- The background hypothesis is needed: if residue `2` had background probability `0`, the
peptide `(2, 2)`, whose entries are also `0`, would score `0 / 0 = 0`, not `1`. -/
example : substrateScore (!![1, 1; 1, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) R₀ ![1 / 2, 1 / 2, 0]
    ![2, 2] = 0 := by
  norm_num [substrateScore, Fin.prod_univ_two]

/-- The nonzero-total hypothesis is needed: a column with no randomized signal has specificity
entries `0 / 0 = 0`, which sum to `0`, not `1`. -/
example : ∑ b ∈ R₀, (!![0; 0; 5] : Matrix (Fin 3) (Fin 1) ℝ) b 0 /
    ∑ c ∈ R₀, (!![0; 0; 5] : Matrix (Fin 3) (Fin 1) ℝ) c 0 = 0 := by
  norm_num
