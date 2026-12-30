/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.ShortenedChain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset
open scoped NNReal

namespace Cslib.Algorithms.Lean.Parallel

-- Both jobs start at time zero. The first has duration zero, and the second is shortened.
example :
    let p : Fin 2 → ℝ≥0 := fun i => if i = 0 then 0 else 3 / 2
    let q : Fin 2 → ℝ≥0 := fun i => if i = 0 then 0 else 1 / 2
    (∑ i, q i) ≤ ∑ i, p i ∧ (∑ i, p i) ≤ 3 / 2 := by
  intro p q
  have hp : ∀ i, q i ≤ p i := by
    intro i
    fin_cases i <;> norm_num [p, q]
    apply div_le_div_of_nonneg_right <;> norm_num
  have hs : ∀ i j : Fin 2, i < j → (0 : ℝ≥0) + p i ≤ 0 := by
    intro i j hij
    have hi : i = 0 := by omega
    simp [hi, p]
  obtain ⟨hle, hsum⟩ := shortened_chain_duration_bound (· < ·) (· < ·)
    (fun _ _ h => h) p q (fun _ => 0) hp hs univ univ_nonempty
    (fun _ _ _ _ h => lt_or_gt_of_ne h)
  refine ⟨hle, hsum.trans (sup'_le _ _ ?_)⟩
  intro i _
  fin_cases i <;> norm_num [p]

-- Drop the only precedence constraint and shorten the singleton chain to zero.
example :
    let s : Fin 2 → ℝ≥0 := fun i => if i = 0 then 0 else 1
    (0 : ℝ≥0) ≤ 1 ∧ 1 ≤ univ.sup' univ_nonempty (fun i => s i + 1) := by
  intro s
  let : IsStrictOrder (Fin 2) (fun _ _ => False) :=
    { irrefl := fun _ h => h, trans := fun _ _ _ h _ => h }
  have hs : ∀ i j : Fin 2, i < j → s i + 1 ≤ s j := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j ≠ 0 := by omega
    simp [hi, hj, s]
  simpa only [sum_singleton] using shortened_chain_duration_bound (· < ·) (fun _ _ => False)
    (fun _ _ h => h.elim) (fun _ => 1) (fun _ => 0) s (by simp) hs
    {1} (singleton_nonempty 1) (by simp)

end Cslib.Algorithms.Lean.Parallel
