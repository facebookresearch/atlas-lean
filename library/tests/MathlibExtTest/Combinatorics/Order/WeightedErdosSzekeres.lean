/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Order.WeightedErdosSzekeres
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Clients of the weighted Erdős–Szekeres theorem

A use of `weightedErdosSzekeres_holds` on four concrete weights.
-/

open MathlibExt.Combinatorics.ErdosProblem1026Wanted

namespace MathlibExtTest.WeightedErdosSzekeres

/-- Four distinct positive weights with sum `1`. -/
private noncomputable def weights : Fin (2 ^ 2) → ℝ := ![1 / 10, 4 / 10, 2 / 10, 3 / 10]

/-- Some monotone subsequence of the four weights has sum at least `1 / 2`. -/
example : ∃ S ∈ monotonicSubsequenceSums weights, 1 / (2 : ℝ) ≤ S := by
  have h := weightedErdosSzekeres_holds 2 (by norm_num) weights ?_ ?_ ?_
  · simpa using h
  · intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first | rfl | (exfalso; norm_num [weights] at hab)
  · intro i
    fin_cases i <;> norm_num [weights]
  · simp [weights, Fin.sum_univ_four]
    norm_num

/-- A single weight `1` is itself a monotone subsequence of sum `1`. -/
example : ∃ S ∈ monotonicSubsequenceSums (fun _ : Fin (1 ^ 2) => (1 : ℝ)), 1 ≤ S := by
  have h := weightedErdosSzekeres_holds 1 (by norm_num) (fun _ => 1) ?_ (fun _ => by norm_num) ?_
  · simpa using h
  · intro a b _
    have ha := a.isLt
    have hb := b.isLt
    norm_num at ha hb
    exact Fin.ext (by omega)
  · simp

end MathlibExtTest.WeightedErdosSzekeres
