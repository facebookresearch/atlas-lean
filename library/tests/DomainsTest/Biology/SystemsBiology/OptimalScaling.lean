/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.OptimalScaling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of optimal scaling
-/

open Biology.OptimalScaling

-- Two categories with widths one and gap two, starting from the cut -3.
example : cumulative (-3) (fun _ : Fin 2 => 3) ∈ cuts 2 (-3) 3 3 := by
  refine ⟨by simp [cumulative], ?_, ?_⟩
  · simp only [cumulative, Finset.sum_filter, Fin.sum_univ_two]
    norm_num [Fin.lt_def]
  · intro i
    simp only [cumulative, Finset.sum_filter, Fin.sum_univ_two]
    fin_cases i <;> norm_num [Fin.lt_def]

-- The lower bound includes the gap, including in the first category.
example : intervals 2 (fun j : Fin 3 => 3 * j.val - 3) ∈ bounds 2 2 1 := by
  constructor
  · intro i; fin_cases i <;> norm_num [intervals]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [intervals, Fin.lt_def] at *

-- Both sides of the same interval contribute, with unequal weights.
example : loss (fun _ : Fin 2 => (0 : Fin 1)) (fun i => if i = 0 then -2 else 4)
    (fun i => if i = 0 then 3 else 2) (fun _ => 0, fun _ => 1) = 30 := by
  norm_num [loss, Fin.sum_univ_two]

-- Ties across categories give zero loss, even when an intermediate category is empty.
example (b) (hb : b ∈ bounds 3 0 0)
    (h : IsMinOn (loss (fun i : Fin 2 => if i = 0 then 0 else 2) (fun _ => 7) (fun _ => 1))
      (bounds 3 0 0) b) :
    loss (fun i : Fin 2 => if i = 0 then 0 else 2) (fun _ => 7) (fun _ => 1) b = 0 := by
  exact ((optimalScaling (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 2)
    (fun _ => 7) (fun _ => 1) (fun _ => zero_lt_one)).2.1 b hb h).mpr fun _ _ _ => le_rfl
