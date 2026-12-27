/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.ReversibleDiscordantPairStoppingBalance
public meta import CSLibExt.Algorithms.Lean.Probability.ReversibleDiscordantPairStoppingBalance

import Mathlib.Tactic
open PairStop

private def K (i j : Fin 3) : ℚ :=
  if i = 2 ∨ j = 2 then 1/3 else if i = j then 5/12 else 1/4

example : K 0 0 ≠ K 2 2 := by norm_num [K]
example (i : Fin 3) : (∑ j, K i j * K j j) = 7/18 := by
  fin_cases i <;> norm_num [Fin.sum_univ_three,K]
example (i : Fin 3) : (∑ j, K i j) = 1 := by
  fin_cases i <;> norm_num [Fin.sum_univ_three,K]

-- With unit masses, one failed pair leaves mass 7/18 at each site, and the pooled table at
-- horizon two puts mass (1 + 7/18) / 4 on each off-diagonal pair.
#guard survivors K (fun _ => 1) 1 0 = 7/18
#guard survivors K (fun _ => 1) 2 1 = 49/324
#guard output K (fun _ => 1) 2 0 1 = (1 + 7/18) * (1/4)
#guard output K (fun _ => 1) 2 1 1 = 0

-- `balance` turns the symmetric pooled table into the survivor law $(7/18)^b$.
example (b : ℕ) (i : Fin 3) : survivors K (fun _ => 1) b i = (7/18)^b := by
  obtain ⟨c, hc, hs⟩ := (balance K (fun _ => 1) (fun _ => one_pos)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [K])
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [K]) 2 le_rfl).1
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        norm_num [output, survivors, K, Fin.sum_univ_three, Finset.sum_range_succ])
  have h0 := hc 0
  norm_num [Fin.sum_univ_three, K] at h0
  rw [hs, ← h0, one_mul]

