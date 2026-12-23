/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Hybrid.DwellTime
import Mathlib.Tactic.NormNum

/-! An immediate jump at time `-2` followed by unit intervals. -/

noncomputable section

namespace ControlTheory.Hybrid

private def clock (i : ℕ) : ℝ := ((i - 1 : ℕ) : ℝ) - 2

private def countingTrace : Trajectory ℕ 1 ⊤ where
  time := {
    interval := fun i ↦ {
      start := clock i.val
      stop := ↑(clock (i.val + 1))
      rightClosed := True
      start_le_stop := WithTop.coe_le_coe.mpr (by
        unfold clock
        gcongr
        exact Nat.le_succ _)
      stop_ne_top := fun _ ↦ WithTop.coe_ne_top }
    joins := fun _ _ ↦ ⟨trivial, rfl⟩ }
  mode i _ := i.val
  state _ _ := 0

private def counter : Automaton ℕ 1 where
  field _ _ := 0
  locallyLipschitz _ := LocallyLipschitz.const 0
  init := {(0, 0)}
  domain _ := Set.univ
  edges := {e | e.2 = e.1 + 1}
  guard _ := Set.univ
  reset _ x := {x}

private theorem counting_exec : counter.IsExecution countingTrace where
  start_mem i := by
    rw [TimeInterval.times_eq_Icc _ (countingTrace.time.jumpTime_eq_stop i.val).1
      (countingTrace.time.jumpTime_eq_stop i.val).2]
    exact Set.left_mem_Icc.mpr (WithTop.coe_le_coe.mp
      (countingTrace.time.interval i).start_le_stop)
  initial := rfl
  jump _ _ := ⟨rfl, Set.mem_univ _, rfl⟩
  mode_eq _ _ _ := rfl
  flow _ _ _ := hasDerivWithinAt_const _ _ _
  domain_mem _ _ _ _ := Set.mem_univ _

example : countingTrace.time.duration 0 = 0 := sub_self _

private theorem unit_dwell (i : ℕ) (hi : 1 ≤ i) : 1 ≤ countingTrace.time.duration i := by
  change 1 ≤ clock (i + 1) - clock i
  rw [clock, clock, Nat.add_sub_cancel, Nat.cast_sub hi, Nat.cast_one]
  simp

-- The count includes a transition exactly at the horizon, even at the initial instant.
example : {k | countingTrace.time.jumpTime k ≤ -2}.encard = 1 := by
  have hc := (counting_exec.dwell_time zero_lt_one unit_dwell).2.2.2 (-2) (by
    norm_num [TimeSet.startTime, countingTrace, clock])
  apply le_antisymm
  · norm_num [TimeSet.startTime, countingTrace, clock] at hc ⊢
    exact hc
  · rw [← Set.encard_singleton (0 : ℕ)]
    apply Set.encard_mono
    exact Set.singleton_subset_iff.mpr (show clock 1 ≤ -2 by norm_num [clock])

-- The geometric time set really has all its jumps by time 2 relative to its start.
example : ∃ τ : TimeSet ⊤, τ.IsZeno ∧ ∀ k, τ.jumpTime k - τ.startTime 0 ≤ 2 := by
  obtain ⟨τ, _, hp, hs, hz, _⟩ := TimeSet.exists_geometric_zeno
  refine ⟨τ, hz, fun k ↦ ?_⟩
  rw [TimeSet.jumpTime, ← Finset.sum_range_sub τ.startTime]
  exact sum_le_hasSum (Finset.range (k + 1)) (fun i _ ↦ (hp i).le) hs

end ControlTheory.Hybrid
