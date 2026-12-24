/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.PulseNetwork
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for pulse-coupled firing events
-/

open Domains.Biology.Neuroscience Finset

noncomputable section

private def chain : PulseNetwork 3 where
  α := -1
  θ := 1
  β := 2
  τ := 1
  H j i := if j = 0 ∧ i = 1 then 1 else if j = 1 ∧ i = 2 then 1
    else if j = 0 ∧ i = 2 then -2 else 0
  floor_neg := by norm_num
  threshold_pos := by norm_num
  threshold_lt := by norm_num
  tau_pos := by norm_num

-- A threshold hit at 0 recruits 1, whose pulse recruits 2 in the third round.
example : chain.avalanche (fun i => if i = 0 then 1 else 0) = univ := by
  let W : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
  have one : chain.recruit W ∅ = {0} := by
    ext i
    fin_cases i <;> norm_num [PulseNetwork.recruit, W, chain]
  have two : chain.recruit W {0} = {0, 1} := by
    ext i
    fin_cases i <;> norm_num [PulseNetwork.recruit, W, chain]
  have three : chain.recruit W {0, 1} = univ := by
    ext i
    fin_cases i <;> norm_num [PulseNetwork.recruit, W, chain]
  change chain.recruit W (chain.recruit W (chain.recruit W ∅)) = univ
  rw [one, two, three]

-- With simultaneous firings at 0 and 1, excitation suffices even though the net pulse is negative.
example : 2 ∈ chain.recruit 0 {0, 1} := by
  norm_num [PulseNetwork.recruit, chain]

-- There is no spontaneous seed at zero at the instant before free evolution.
example : chain.avalanche 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  have h : chain.recruit 0 ∅ ⊆ ∅ := by simp [PulseNetwork.recruit, chain]
  exact fun i hi => notMem_empty i (chain.avalanche_subset 0 h hi)

-- Free evolution from zero, in contrast, gives a simultaneous event and a reset.
example : chain.firingSet 0 = univ ∧ chain.returnMap 0 = 0 :=
  ⟨chain.firingSet_const chain.threshold_pos, chain.returnMap_zero⟩

private def inhibitory : PulseNetwork 2 where
  α := -1
  θ := 1
  β := 2
  τ := 1
  H _ _ := -2
  floor_neg := by norm_num
  threshold_pos := by norm_num
  threshold_lt := by norm_num
  tau_pos := by norm_num

-- At log 2 the free voltages are 1 and 1/2. The second neuron hits the floor, not reset.
example : inhibitory.returnMap (fun i => if i = 0 then 0 else -1) 1 = -1 := by
  let V : Fin 2 → ℝ := fun i => if i = 0 then 0 else -1
  have ht : inhibitory.nextTime V = Real.log 2 := by
    apply le_antisymm
    · refine (inf'_le (inhibitory.hitTime V) (mem_univ 0)).trans ?_
      norm_num [PulseNetwork.hitTime, V, inhibitory]
    · apply le_inf'
      intro i _
      fin_cases i <;> norm_num [PulseNetwork.hitTime, V, inhibitory]
      exact Real.log_le_log (by norm_num) (by norm_num)
  let W := inhibitory.flow V (inhibitory.nextTime V)
  have hW : W 1 = 1 / 2 := by
    simp only [W, ht, PulseNetwork.flow]
    norm_num [V, inhibitory, Real.exp_neg, Real.exp_log]
  have h0 : W 0 = inhibitory.θ := by
    simp only [W, ht, PulseNetwork.flow]
    norm_num [V, inhibitory, Real.exp_neg, Real.exp_log]
  have hJ : inhibitory.firingSet V = {0} := by
    refine Subset.antisymm (inhibitory.avalanche_subset W ?_)
      (singleton_subset_iff.mpr (inhibitory.mem_avalanche_of_threshold W h0))
    intro i hi
    fin_cases i
    · simp
    · norm_num [PulseNetwork.recruit, hW, inhibitory] at hi
  change inhibitory.returnMap V 1 = -1
  rw [PulseNetwork.returnMap, hJ]
  change (if (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) then 0 else
    max inhibitory.α (W 1 + ∑ j ∈ ({0} : Finset (Fin 2)), inhibitory.H j 1)) = -1
  norm_num [hW, inhibitory]
