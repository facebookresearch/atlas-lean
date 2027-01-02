/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NoisyQuicksort
import Mathlib.Tactic

/-! # Tests for noisy quicksort with Bradley–Terry comparisons

* Two items with weights $3$ and $1$: the first comes before the second with probability $3/4$.
* Three items with weights $3$, $2$, $1$: the pairwise probabilities $3/5$, $3/4$ and $2/3$, the
  mean positions $13/20$, $14/15$ and $17/12$, which add up to $0 + 1 + 2 = 3$, and an output that
  is a permutation of the list.
* Three items with equal rewards: the order $(2, 0, 1)$ has probability $1/6$.
* The order first, third, second: $11/60$ under noisy quicksort and $1/6$ under the Plackett–Luce
  law.

The lists are explicit and their items distinct. The example on permutations assumes that the list
is an output of positive probability. -/

namespace CSLibExtTest.MachineLearning.NoisyQuicksort

open Cslib.MachineLearning Cslib.MachineLearning.NoisyQuicksort

-- The weights of three items.
private noncomputable def w : Fin 3 → ℝ := ![3, 2, 1]

-- The rewards, the logarithms of the weights, for one prompt.
private noncomputable def R (z : Unit × Fin 3) : ℝ := Real.log (w z.2)

-- The Bradley–Terry probability of these rewards is a ratio of weights.
private theorem bt (a b : Fin 3) : bradleyTerry R () a b = w a / (w a + w b) := by
  have h0 : ∀ c : Fin 3, 0 < w c := by
    intro c
    fin_cases c <;> norm_num [w]
  simp only [bradleyTerry, R, Real.exp_log (h0 a), Real.exp_log (h0 b)]

-- Two items with weights `3` and `1`: the first comes before the second with probability `3/4`.
example : ∑ o ∈ ([0, 2] : List (Fin 3)).permutations.toFinset with o.idxOf 0 < o.idxOf 2,
    (noisyQuicksort R () [0, 2] o).toReal = 3 / 4 := by
  rw [sum_before R () (by decide) (by decide) (by decide) (by decide), bt]
  norm_num [w]

-- Three items: the first comes before the second with probability `3/5`.
example : ∑ o ∈ ([0, 1, 2] : List (Fin 3)).permutations.toFinset with o.idxOf 0 < o.idxOf 1,
    (noisyQuicksort R () [0, 1, 2] o).toReal = 3 / 5 := by
  rw [sum_before R () (by decide) (by decide) (by decide) (by decide), bt]
  norm_num [w]

-- The first comes before the third with probability `3/4`.
example : ∑ o ∈ ([0, 1, 2] : List (Fin 3)).permutations.toFinset with o.idxOf 0 < o.idxOf 2,
    (noisyQuicksort R () [0, 1, 2] o).toReal = 3 / 4 := by
  rw [sum_before R () (by decide) (by decide) (by decide) (by decide), bt]
  norm_num [w]

-- The second comes before the third with probability `2/3`.
example : ∑ o ∈ ([0, 1, 2] : List (Fin 3)).permutations.toFinset with o.idxOf 1 < o.idxOf 2,
    (noisyQuicksort R () [0, 1, 2] o).toReal = 2 / 3 := by
  rw [sum_before R () (by decide) (by decide) (by decide) (by decide), bt]
  norm_num [w]

-- The mean position of the first item, counted from `0`, is `2/5 + 1/4 = 13/20`.
example : ∑ o ∈ ([0, 1, 2] : List (Fin 3)).permutations.toFinset,
    (noisyQuicksort R () [0, 1, 2] o).toReal * o.idxOf 0 = 13 / 20 := by
  rw [sum_idxOf R () (by decide) (by decide),
    show ([0, 1, 2] : List (Fin 3)).toFinset.erase 0 = {1, 2} by decide,
    Finset.sum_pair (by decide), bt, bt]
  norm_num [w]

-- The mean position of the second item is `3/5 + 1/3 = 14/15`.
example : ∑ o ∈ ([0, 1, 2] : List (Fin 3)).permutations.toFinset,
    (noisyQuicksort R () [0, 1, 2] o).toReal * o.idxOf 1 = 14 / 15 := by
  rw [sum_idxOf R () (by decide) (by decide),
    show ([0, 1, 2] : List (Fin 3)).toFinset.erase 1 = {0, 2} by decide,
    Finset.sum_pair (by decide), bt, bt]
  norm_num [w]

-- The mean position of the third item is `3/4 + 2/3 = 17/12`.
example : ∑ o ∈ ([0, 1, 2] : List (Fin 3)).permutations.toFinset,
    (noisyQuicksort R () [0, 1, 2] o).toReal * o.idxOf 2 = 17 / 12 := by
  rw [sum_idxOf R () (by decide) (by decide),
    show ([0, 1, 2] : List (Fin 3)).toFinset.erase 2 = {0, 1} by decide,
    Finset.sum_pair (by decide), bt, bt]
  norm_num [w]

-- Every output of the sort on three items is a permutation of the list.
example {o : List (Fin 3)} (ho : o ∈ (noisyQuicksort R () [0, 1, 2]).support) :
    o.Perm [0, 1, 2] :=
  perm_of_mem_support R () ho

-- With equal rewards, the order third, first, second of three items has probability `1/6`.
example : (noisyQuicksort (fun _ : Unit × Fin 3 => (0 : ℝ)) () [0, 1, 2] [2, 0, 1]).toReal =
    1 / 6 := by
  rw [apply_of_const _ () (by decide) (c := 0) (fun _ _ => rfl) (by decide)]
  norm_num [Nat.factorial]

-- The order first, third, second: `11/60` under noisy quicksort, `1/6` under Plackett–Luce.
example : (noisyQuicksort R () [0, 1, 2] [0, 2, 1]).toReal = 11 / 60 ∧
    plackettLuce R () id (Equiv.swap 1 2) = 1 / 6 :=
  ne_plackettLuce

-- The two values differ.
example : (noisyQuicksort R () [0, 1, 2] [0, 2, 1]).toReal ≠
    plackettLuce R () id (Equiv.swap 1 2) := by
  have h : (noisyQuicksort R () [0, 1, 2] [0, 2, 1]).toReal = 11 / 60 ∧
      plackettLuce R () id (Equiv.swap 1 2) = 1 / 6 := ne_plackettLuce
  rw [h.1, h.2]
  norm_num

end CSLibExtTest.MachineLearning.NoisyQuicksort
