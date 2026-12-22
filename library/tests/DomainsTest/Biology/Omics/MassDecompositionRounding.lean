/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.MassDecompositionRounding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset
open Domains.Biology.Omics.MassDecompositionRounding

/-! ### Integer decompositions -/

-- `10 = 2 c₀ + 3 c₁ + 5 c₂` has four solutions in natural numbers.
example : intDecompositions ![2, 3, 5] 10 = {![5, 0, 0], ![2, 2, 0], ![1, 1, 1], ![0, 0, 2]} := by
  decide +kernel

-- A negative integer has no decomposition over positive masses.
example : intDecompositions ![2, 3] (-1) = ∅ := by
  decide

/-! ### A decomposition that only the corrected interval finds -/

-- One mass `1.4` and `b = 1`: the rounded mass is `2`, and `Δ = (2 - 1.4) / 1.4 = 3 / 7`.
private lemma maxRelRoundingError_one : maxRelRoundingError 1 ![(1.4 : ℝ)] = 3 / 7 := by
  rw [maxRelRoundingError, ciSup_unique]
  norm_num [relRoundingError]

-- `c = (2)` is a decomposition of `[2.8, 2.8]`.
example : IsDecomposition ![(1.4 : ℝ)] 2.8 2.8 ![2] := by
  norm_num [IsDecomposition, Fin.sum_univ_succ]

-- Its rounded mass `4` lies outside the naive interval `[⌈2.8⌉, ⌈2.8⌉] = [3, 3]`...
example : ⌈(1 : ℝ) * 2.8⌉ < ∑ j, ⌈(1 : ℝ) * ![(1.4 : ℝ)] j⌉ * (![2] j : ℕ) := by
  norm_num [Fin.sum_univ_succ]

-- ... and equals the upper end `⌊2.8 + Δ 2.8⌋ = ⌊4⌋` of the corrected interval: the bound is
-- attained.
example :
    ∑ j, ⌈(1 : ℝ) * ![(1.4 : ℝ)] j⌉ * (![2] j : ℕ) =
      ⌊(1 : ℝ) * 2.8 + maxRelRoundingError 1 ![(1.4 : ℝ)] * 2.8⌋ := by
  rw [maxRelRoundingError_one]
  norm_num [Fin.sum_univ_succ]

/-! ### A false positive that the real check removes -/

-- Masses `1.4, 3` and `b = 1`: the rounded masses are `2, 3`, and `Δ = max (3 / 7) 0 = 3 / 7`.
private lemma maxRelRoundingError_two : maxRelRoundingError 1 ![(1.4 : ℝ), 3] = 3 / 7 := by
  have h : relRoundingError 1 ![(1.4 : ℝ), 3] = ![3 / 7, 0] := by
    funext j
    fin_cases j <;> norm_num [relRoundingError]
  refine le_antisymm (ciSup_le fun j => ?_) ?_
  · rw [h]
    fin_cases j <;> norm_num
  · have : relRoundingError 1 ![(1.4 : ℝ), 3] 0 ≤ maxRelRoundingError 1 ![(1.4 : ℝ), 3] :=
      le_ciSup (Finite.bddAbove_range _) 0
    rwa [h] at this

-- For `[l, u] = [2.9, 3]` the corrected integer interval is `[⌈2.9⌉, ⌊3 + 9 / 7⌋] = [3, 4]`.
example :
    ⌈(1 : ℝ) * 2.9⌉ = 3 ∧ ⌊(1 : ℝ) * 3 + maxRelRoundingError 1 ![(1.4 : ℝ), 3] * 3⌋ = 4 := by
  rw [maxRelRoundingError_two]
  norm_num

-- The integer decompositions of `3` and `4` over `2, 3` are `(0, 1)` and `(2, 0)`.
private lemma biUnion_three_four :
    (Icc (3 : ℤ) 4).biUnion (intDecompositions ![2, 3]) = {![0, 1], ![2, 0]} := by
  decide

-- `(0, 1)`, of mass `3`, is a decomposition of `[2.9, 3]`; `(2, 0)`, of mass `2.8`, is not.
private lemma isDecomposition_zero_one : IsDecomposition ![(1.4 : ℝ), 3] 2.9 3 ![0, 1] := by
  norm_num [IsDecomposition, Fin.sum_univ_succ]

private lemma not_isDecomposition_two_zero : ¬ IsDecomposition ![(1.4 : ℝ), 3] 2.9 3 ![2, 0] := by
  norm_num [IsDecomposition, Fin.sum_univ_succ]

-- Keeping the vectors that pass the real check leaves exactly `(0, 1)`.
private lemma filter_three_four :
    {c ∈ (Icc (3 : ℤ) 4).biUnion (intDecompositions ![2, 3]) |
      IsDecomposition ![(1.4 : ℝ), 3] 2.9 3 c} = {![0, 1]} := by
  simp [biUnion_three_four, filter_insert, filter_singleton, isDecomposition_zero_one,
    not_isDecomposition_two_zero]

-- So, by the enumeration clause of the main theorem, `(0, 1)` is the only decomposition of
-- `[2.9, 3]` over the masses `1.4, 3`.
example (c : Fin 2 → ℕ) : IsDecomposition ![(1.4 : ℝ), 3] 2.9 3 c ↔ c = ![0, 1] := by
  have hpos : ∀ j, 0 < ![(1.4 : ℝ), 3] j := by
    intro j
    fin_cases j <;> norm_num
  have hround : (fun j => ⌈(1 : ℝ) * ![(1.4 : ℝ), 3] j⌉) = ![2, 3] := by
    funext j
    fin_cases j <;> norm_num
  have hl : ⌈(1 : ℝ) * 2.9⌉ = 3 := by norm_num
  have hu : ⌊(1 : ℝ) * 3 + maxRelRoundingError 1 ![(1.4 : ℝ), 3] * 3⌋ = 4 := by
    rw [maxRelRoundingError_two]
    norm_num
  have h := (roundingCorrectedDecomposition_spec hpos one_pos (by norm_num : (0 : ℝ) < 2.9)
    (by norm_num : (2.9 : ℝ) ≤ 3)).2.2.2.1 c
  rw [hround, hl, hu, filter_three_four, mem_singleton] at h
  exact h.symm

/-! ### No masses -/

-- With no masses the supremum `Δ` is `sSup ∅ = 0`.
example (b : ℝ) : maxRelRoundingError b (![] : Fin 0 → ℝ) = 0 :=
  Real.iSup_of_isEmpty _
