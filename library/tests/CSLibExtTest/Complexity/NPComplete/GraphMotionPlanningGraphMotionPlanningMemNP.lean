/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphMotionPlanningGraphMotionPlanningMemNP

/-! # Acceptance tests for GRAPH MOTION PLANNING -/

namespace CSLibExtTest.Complexity.NPComplete.GraphMotionPlanningGraphMotionPlanningMemNP

open MetaMathlibExt.Complexity.NPComplete.GraphMotionPlanning
open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode)

private abbrev corridor (k : ℕ) : GraphMotionPlanningInstance :=
  (3, [(0, 1), (1, 2)], 0, 1, [1], k)

private theorem corridor_wellFormed {k : ℕ} (hk : 0 < k) : WellFormed (corridor k) := by
  have h01 : (Graph (corridor k)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph (corridor k)).Adj 1 2 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hE : ([(0, 1), (1, 2)] : List (ℕ × ℕ)).Nodup ∧ ∀ e ∈ ([(0, 1), (1, 2)] : List (ℕ × ℕ)),
      e.1 < 3 ∧ e.2 < 3 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ ([(0, 1), (1, 2)] : List (ℕ × ℕ)) := by
    decide
  refine ⟨hE, SimpleGraph.Connected.mk (fun u v => ?_), (by decide : 0 < 3),
    (by decide : 1 < 3), (by decide : ([1] : List ℕ).Nodup),
    (by decide : ∀ w ∈ ([1] : List ℕ), w < 3), (by decide : (0 : ℕ) ∉ ([1] : List ℕ)), hk⟩
  have h (a : Fin 3) : (Graph (corridor k)).Reachable 1 a := by
    fin_cases a
    · exact h01.symm.reachable
    · rfl
    · exact h12.reachable
  exact (h u).symm.trans (h v)

private theorem corridor_feasible : GraphMotionPlanningFeasible (corridor 2) := by
  refine ⟨2, le_rfl, fun j => if j < 2 then 0 else 1, fun j => if j = 0 then {1} else {2},
    rfl, by decide, rfl, ?_⟩
  intro j hj
  have he : j = 0 ∨ j = 1 := by omega
  rcases he with rfl | rfl
  · change Step (Graph (corridor 2)) 0 {1} 0 {2}
    exact Or.inr ⟨rfl, 1, by simp, 2, by simp [Graph, Cslib.Complexity.Karp.edgeGraph],
      by decide, by decide, by decide⟩
  · change Step (Graph (corridor 2)) 0 {2} 1 {2}
    exact Or.inl ⟨by simp [Graph, Cslib.Complexity.Karp.edgeGraph], by decide, rfl⟩

/-- First clear the goal with an obstacle move, then move the robot. -/
private theorem corridor_accepts : graphMotionPlanningDec (bitEncode (corridor 2)) = true := by
  simp [graphMotionPlanningDec, corridor_wellFormed (by decide : 0 < 2),
    corridor_feasible]

/-- The same instance with one move available is well formed and infeasible. -/
private theorem corridor_rejects :
    WellFormed (corridor 1) ∧ graphMotionPlanningDec (bitEncode (corridor 1)) = false := by
  have hf : ¬ GraphMotionPlanningFeasible (corridor 1) := by
    rintro ⟨τ, hτ, R, O, h0, hO, hgoal, hstep⟩
    have hR0 : R 0 = 0 := Fin.ext h0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hτ with rfl | rfl
    · simp [hR0] at hgoal
    · have hR1 : R 1 = 1 := Fin.ext hgoal
      have hm : (1 : Fin 3) ∈ O 0 := by rw [hO]; decide
      rcases hstep 0 (by decide) with ⟨_, he, _⟩ | ⟨he, _⟩
      · rw [hR1] at he
        exact he hm
      · rw [hR1, hR0] at he
        exact (by decide : (1 : Fin 3) ≠ 0) he
  exact ⟨corridor_wellFormed (by decide), by simp [graphMotionPlanningDec, hf]⟩

/-- A truncated encoding is rejected. -/
private theorem truncated_rejects : graphMotionPlanningDec [true] = false := by
  have h : bitDecode (α := GraphMotionPlanningInstance) [true] = none := rfl
  simp [graphMotionPlanningDec, h]

/-- Zero budget makes this otherwise valid instance malformed. -/
private theorem malformed_rejects : graphMotionPlanningDec (bitEncode (corridor 0)) = false := by
  have hw : ¬ WellFormed (corridor 0) := fun h => (Nat.lt_irrefl 0) h.2.2.2.2.2.2.2
  simp [graphMotionPlanningDec, hw]

/-- The NP verifier has a bounded certificate for the two-move plan. Each rejected input rules
out every certificate within its own polynomial length bound. -/
example :
    ∃ p : Polynomial ℕ, ∃ verifier : (List Bool × List Bool) → Bool,
      Cslib.Complexity.IsPolyTime verifier ∧
      (∃ w, w.length ≤ p.eval (bitEncode (corridor 2)).length ∧
        verifier (bitEncode (corridor 2), w) = true) ∧
      (∀ w, w.length ≤ p.eval (bitEncode (corridor 1)).length →
        verifier (bitEncode (corridor 1), w) = false) ∧
      (∀ w, w.length ≤ p.eval (bitEncode (corridor 0)).length →
        verifier (bitEncode (corridor 0), w) = false) ∧
      (∀ w, w.length ≤ p.eval [true].length → verifier ([true], w) = false) := by
  obtain ⟨p, v, hp, hv⟩ := graphMotionPlanning_mem_NP
  refine ⟨p, v, hp, (hv _).mp corridor_accepts, ?_, ?_, ?_⟩
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hvw
    have h := (hv _).mpr ⟨w, hw, hvw⟩
    rw [corridor_rejects.2] at h
    contradiction
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hvw
    have h := (hv _).mpr ⟨w, hw, hvw⟩
    rw [malformed_rejects] at h
    contradiction
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hvw
    have h := (hv _).mpr ⟨w, hw, hvw⟩
    rw [truncated_rejects] at h
    contradiction

end CSLibExtTest.Complexity.NPComplete.GraphMotionPlanningGraphMotionPlanningMemNP
