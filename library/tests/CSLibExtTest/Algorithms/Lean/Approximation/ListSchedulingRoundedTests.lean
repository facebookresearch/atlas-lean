/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.ListSchedulingRounded
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for list scheduling with rounded processing times

* Jobs of lengths `1`, `3/2` and `1/2`, in that order, with ticks of `1/2` on two machines: the
  list schedule takes `3` ticks, that is `3/2`, and the bound for the assignment of `3/2` to one
  machine and of `1/2` and `1` to the other is `(2 - 1/2) * (3/2 + (1/2) * 2) = 15/4`.
* Four jobs of length `1/10` with ticks of `1` on two machines: the list schedule takes `2` ticks,
  more than `(2 - 1/2)` times the makespan `1/5` of two jobs per machine, so the bound needs its
  tick term.
-/

namespace Cslib.Algorithms.Lean.Scheduling

/-! ### Three jobs in a different order -/

private theorem ticks_three :
    ([1, 3 / 2, 1 / 2] : List ℝ).map (fun p => ⌈p / (1 / 2)⌉₊) = [2, 3, 1] := by
  norm_num

private theorem makespan_three : makespan (listSchedule 2 [2, 3, 1]).ret = 3 := by
  decide +kernel

private theorem sum_three :
    ∑ i, ((![[3 / 2], [1 / 2, 1]] : Fin 2 → List ℝ) i : Multiset ℝ) =
      (([3 / 2, 1 / 2, 1] : List ℝ) : Multiset ℝ) := by
  simp [Fin.sum_univ_two]

private theorem perm_three : ([1, 3 / 2, 1 / 2] : List ℝ).Perm [3 / 2, 1 / 2, 1] :=
  (List.Perm.swap (3 / 2) 1 [1 / 2]).trans (List.Perm.cons _ (List.Perm.swap (1 / 2) 1 []))

-- The list schedule takes `3/2`, and the bound is `15/4`.
example :
    (1 / 2 : ℝ) * (makespan (listSchedule 2
        (([1, 3 / 2, 1 / 2] : List ℝ).map fun p => ⌈p / (1 / 2)⌉₊)).ret : ℝ) = 3 / 2 ∧
      (2 - 1 / ((2 : ℕ) : ℝ)) *
        (Finset.univ.sup' Finset.univ_nonempty
            (fun i => ((![[3 / 2], [1 / 2, 1]] : Fin 2 → List ℝ) i).sum) +
          1 / 2 * ((Finset.univ.sup
            fun i => ((![[3 / 2], [1 / 2, 1]] : Fin 2 → List ℝ) i).length : ℕ) : ℝ)) =
        15 / 4 ∧
      (1 / 2 : ℝ) * (makespan (listSchedule 2
        (([1, 3 / 2, 1 / 2] : List ℝ).map fun p => ⌈p / (1 / 2)⌉₊)).ret : ℝ) ≤
      (2 - 1 / ((2 : ℕ) : ℝ)) *
        (Finset.univ.sup' Finset.univ_nonempty
            (fun i => ((![[3 / 2], [1 / 2, 1]] : Fin 2 → List ℝ) i).sum) +
          1 / 2 * ((Finset.univ.sup
            fun i => ((![[3 / 2], [1 / 2, 1]] : Fin 2 → List ℝ) i).length : ℕ) : ℝ)) := by
  refine ⟨?_, ?_, listSchedule_ticks_le [3 / 2, 1 / 2, 1] _ perm_three
    (by norm_num) (by norm_num) _ sum_three⟩
  · rw [ticks_three, makespan_three]
    norm_num
  · have hsum : Finset.univ.sup' Finset.univ_nonempty
        (fun i => ((![[3 / 2], [1 / 2, 1]] : Fin 2 → List ℝ) i).sum) = 3 / 2 := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro i _
        fin_cases i <;> norm_num
      · exact (Finset.le_sup' (fun i => ((![[3 / 2], [1 / 2, 1]] : Fin 2 → List ℝ) i).sum)
          (Finset.mem_univ 0)).trans_eq' (by norm_num)
    have hlen : (Finset.univ.sup
        fun i => ((![[3 / 2], [1 / 2, 1]] : Fin 2 → List ℝ) i).length) = 2 := by
      decide +kernel
    rw [hsum, hlen]
    norm_num

/-! ### The tick term is needed -/

-- Four jobs of length `1/10` take `2` ticks of length `1`, more than `(2 - 1/2) * (1/5)`.
example :
    ¬ (1 : ℝ) * (makespan (listSchedule 2
        (([1 / 10, 1 / 10, 1 / 10, 1 / 10] : List ℝ).map fun p => ⌈p / 1⌉₊)).ret : ℝ) ≤
      (2 - 1 / ((2 : ℕ) : ℝ)) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun _ : Fin 2 => ([1 / 10, 1 / 10] : List ℝ).sum) := by
  have hticks : ([1 / 10, 1 / 10, 1 / 10, 1 / 10] : List ℝ).map (fun p => ⌈p / 1⌉₊) =
      [1, 1, 1, 1] := by
    have h : ⌈(1 / 10 : ℝ) / 1⌉₊ = 1 :=
      Nat.le_antisymm (Nat.ceil_le.mpr (by norm_num))
        (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num)))
    simp only [List.map_cons, List.map_nil, h]
  have hmake : makespan (listSchedule 2 [1, 1, 1, 1]).ret = 2 := by decide +kernel
  rw [hticks, hmake, Finset.sup'_const]
  norm_num

end Cslib.Algorithms.Lean.Scheduling
