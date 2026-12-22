/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.GameTheory.FairDivision.PickingSequence

/-! Tests for weighted envy-freeness and picking sequences. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace MathlibExt.GameTheory.FairDivision.Indivisible.PickingSequence

open scoped NNReal

private def alternating (t : Fin 4) : Fin 2 := ⟨t.val % 2, Nat.mod_lt _ (by decide)⟩

private def consecutive (t : Fin 4) : Fin 2 := if t.val < 2 then 0 else 1

private def unitWeights (_ : Fin 2) : ℝ := 1

private theorem unitWeights_pos (i : Fin 2) : 0 < unitWeights i := by norm_num [unitWeights]

private theorem zero_mem_unitInterval : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num

private theorem alternating_prefixes (k : ℕ) (hk : k ≤ 4) (i j : Fin 2) :
    (prefixCount alternating k j : ℝ) ≤ (prefixCount alternating k i : ℝ) + 1 := by
  have h : prefixCount alternating k j ≤ prefixCount alternating k i + 1 := by
    interval_cases k <;> fin_cases i <;> fin_cases j <;> decide
  exact_mod_cast h

private theorem alternating_guarantees :
    GuaranteesWeightedEnvyFreeness alternating unitWeights 0 1 (Equiv.refl (Fin 4)) := by
  have h := (guaranteesWeightedEnvyFreeness_iff_prefixCount unitWeights unitWeights_pos
    0 zero_mem_unitInterval alternating (Equiv.refl (Fin 4))).mpr
  simpa using h (by simpa [unitWeights] using alternating_prefixes)

-- The final counts agree, but the length-two prefix gives two goods to agent zero.
private theorem final_counts_do_not_suffice : (∀ i j : Fin 2,
    (prefixCount consecutive 4 j : ℝ) ≤ (prefixCount consecutive 4 i : ℝ) + 1) ∧
    ¬ GuaranteesWeightedEnvyFreeness consecutive unitWeights 0 1 (Equiv.refl (Fin 4)) := by
  constructor
  · have h : ∀ i, prefixCount consecutive 4 i = 2 := by
      intro i
      fin_cases i <;> decide
    intro i j
    norm_num [h]
  · intro h
    have hp := (guaranteesWeightedEnvyFreeness_iff_prefixCount unitWeights unitWeights_pos
      0 zero_mem_unitInterval consecutive (Equiv.refl (Fin 4))).mp (by simpa using h)
    have hbad := hp 2 (by decide) 1 0
    have h0 : prefixCount consecutive 2 0 = 2 := by decide
    have h1 : prefixCount consecutive 2 1 = 0 := by decide
    norm_num [unitWeights, h0, h1] at hbad

private theorem prefixCount_empty : prefixCount alternating 0 0 = 0 := by
  rw [prefixCount_eq_card_filter]
  decide

private def constantUtility (_ : Fin 2) (_ : Fin 4) : ℝ≥0 := 1

private theorem identity_isRun :
    IsRun alternating constantUtility (Equiv.refl (Fin 4)) (Equiv.refl (Fin 4)) := by
  rw [isRun_iff]
  intro t s hts
  exact ⟨le_rfl, fun _ => hts⟩

-- Equal values still impose the fixed priority, which the swapped first two picks violate.
private theorem swap_violates_priority :
    ¬ IsRun alternating constantUtility (Equiv.refl (Fin 4)) (Equiv.swap 0 1) := by
  intro h
  have hpriority := (isRun_iff.mp h 0 1 (by decide)).2 rfl
  exact (by decide : ¬ (Equiv.refl (Fin 4)) (Equiv.swap 0 1 0) ≤
    (Equiv.refl (Fin 4)) (Equiv.swap 0 1 1)) hpriority

private theorem allocation_swap_first : allocation alternating (Equiv.swap 0 1) 0 = 1 := by
  have h := allocation_apply_pick alternating (Equiv.swap 0 1) 1
  simpa [show alternating 1 = 1 by decide] using h

private theorem bundle_swap_first :
    bundle (allocation alternating (Equiv.swap 0 1)) 0 = ({1, 2} : Finset (Fin 4)) := by
  rw [bundle_allocation]
  decide

-- Exercise the direct fairness interface on a concrete run, then check the value inequality.
private theorem alternating_run_adjustment :
    ∃ B : Finset (Fin 4), B ⊆ bundle (allocation alternating (Equiv.refl (Fin 4))) 1 ∧
      B.card ≤ 1 ∧
      bundleValue (fun i g => (constantUtility i g : ℝ)) 0
        (bundle (allocation alternating (Equiv.refl (Fin 4))) 1) ≤
      bundleValue (fun i g => (constantUtility i g : ℝ)) 0
        (bundle (allocation alternating (Equiv.refl (Fin 4))) 0) +
      bundleValue (fun i g => (constantUtility i g : ℝ)) 0 B := by
  have hf := guaranteesWeightedEnvyFreeness_iff.mp alternating_guarantees _ _ identity_isRun
  simpa [unitWeights] using isWeightedEnvyFree_iff.mp hf 0 1

private def unequalWeights (i : Fin 2) : ℝ := if i = 0 then 1 else 2

private theorem unequalWeights_pos (i : Fin 2) : 0 < unequalWeights i := by
  fin_cases i <;> norm_num [unequalWeights]

-- Giving the first pick to the lighter agent can fail even when the count gap is at most one.
private theorem lighter_agent_first_fails :
    ¬ GuaranteesWeightedEnvyFreeness (id : Fin 2 → Fin 2) unequalWeights 0 1
      (Equiv.refl (Fin 2)) := by
  intro h
  have hp := (guaranteesWeightedEnvyFreeness_iff_prefixCount unequalWeights unequalWeights_pos
    0 zero_mem_unitInterval id (Equiv.refl (Fin 2))).mp (by simpa using h)
  have hbad := hp 1 (by decide) 1 0
  have h0 : prefixCount (id : Fin 2 → Fin 2) 1 0 = 1 := by decide
  have h1 : prefixCount (id : Fin 2 → Fin 2) 1 1 = 0 := by decide
  norm_num [unequalWeights, h0, h1] at hbad

private theorem empty_sequence_guarantees :
    GuaranteesWeightedEnvyFreeness (Fin.elim0 : Fin 0 → Unit) (fun _ => 1) 1 0
      (Equiv.refl (Fin 0)) := by
  have h := (guaranteesWeightedEnvyFreeness_iff_prefixCount (fun _ : Unit => 1)
    (by intro i; norm_num) 1 (by norm_num) Fin.elim0 (Equiv.refl (Fin 0))).mpr
  simp only [sub_self] at h
  apply h
  intro k hk i j
  cases i
  cases j
  have hcount : prefixCount (Fin.elim0 : Fin 0 → Unit) k () = 0 := by
    simp [prefixCount_eq_card_filter]
  norm_num [hcount]

end MathlibExt.GameTheory.FairDivision.Indivisible.PickingSequence
