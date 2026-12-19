/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Hybrid.Rectangular
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Linter.Style -- shake: keep

/-!
# Tests for rectangular automata

Intervals with rational or infinite endpoints include empty, single-point, half-open and
unbounded intervals, but no two-point set and no interval with an irrational endpoint. A
one-clock automaton that resets its clock to `0` on a self-loop is an initialized timed
automaton. An edge that stops a stopwatch without resetting it breaks initialization, and its
jumps keep both variables. A rate interval `[0, 1]` is not a stopwatch's.
-/

namespace ControlTheory.Hybrid

open Set

private theorem isRatInterval_Icc (p q : ℚ) : IsRatInterval (Icc (p : ℝ) q) :=
  ⟨(p : ℝ), (q : ℝ), .inr ⟨p, rfl⟩, .inr ⟨q, rfl⟩,
    fun _ hx ↦ ⟨(EReal.coe_lt_coe_iff.mp hx.1).le, (EReal.coe_lt_coe_iff.mp hx.2).le⟩,
    fun _ hx ↦ ⟨EReal.coe_le_coe_iff.mpr hx.1, EReal.coe_le_coe_iff.mpr hx.2⟩⟩

private theorem isRatInterval_singleton (q : ℚ) : IsRatInterval {(q : ℝ)} := by
  simpa using isRatInterval_Icc q q

private theorem isRatInterval_univ : IsRatInterval (univ : Set ℝ) :=
  ⟨⊥, ⊤, .inl rfl, .inl rfl, subset_univ _, fun _ _ ↦ ⟨bot_le, le_top⟩⟩

example : IsRatInterval (∅ : Set ℝ) :=
  ⟨0, 0, .inr ⟨0, by simp⟩, .inr ⟨0, by simp⟩,
    fun _ hx ↦ absurd (hx.1.trans hx.2) (lt_irrefl _), empty_subset _⟩

-- A half-open interval: the lower endpoint belongs to it, the upper one does not.
example : IsRatInterval (Ico (0 : ℝ) 1) :=
  ⟨0, 1, .inr ⟨0, by simp⟩, .inr ⟨1, by simp⟩,
    fun _ hx ↦ ⟨(EReal.coe_lt_coe_iff.mp hx.1).le, EReal.coe_lt_coe_iff.mp hx.2⟩,
    fun _ hx ↦ ⟨EReal.coe_le_coe_iff.mpr hx.1, EReal.coe_le_coe_iff.mpr hx.2.le⟩⟩

-- An open ray: the upper endpoint is `+∞`.
example : IsRatInterval (Ioi (1 : ℝ)) :=
  ⟨1, ⊤, .inr ⟨1, by simp⟩, .inl rfl,
    fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx.1,
    fun _ hx ↦ ⟨EReal.coe_le_coe_iff.mpr (le_of_lt hx), le_top⟩⟩

-- A set with a gap is not an interval.
example : ¬ IsRatInterval ({0, 1} : Set ℝ) := by
  rintro ⟨a, b, -, -, hIoo, hIcc⟩
  have h₀ : a ≤ ((0 : ℝ) : EReal) := (hIcc (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ))).1
  have h₁ : ((1 : ℝ) : EReal) ≤ b := (hIcc (by simp : (1 : ℝ) ∈ ({0, 1} : Set ℝ))).2
  have half : (1 / 2 : ℝ) ∈ ({0, 1} : Set ℝ) :=
    hIoo ⟨h₀.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num)),
      (EReal.coe_lt_coe_iff.mpr (by norm_num)).trans_le h₁⟩
  norm_num at half

-- An irrational endpoint is excluded.
example : ¬ IsRatInterval (Icc (0 : ℝ) √2) := by
  rintro ⟨a, b, -, hb, hIoo, hIcc⟩
  have h₀ : a ≤ ((0 : ℝ) : EReal) := (hIcc ⟨le_rfl, Real.sqrt_nonneg 2⟩).1
  have hs : ((√2 : ℝ) : EReal) ≤ b := (hIcc ⟨Real.sqrt_nonneg 2, le_rfl⟩).2
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, √2 < c ∧ (c : EReal) < b := by
    rcases hb with rfl | ⟨q, rfl⟩
    · exact ⟨2, (Real.sqrt_lt' (by norm_num)).mpr (by norm_num), EReal.coe_lt_top 2⟩
    · have hlt : √2 < q := lt_of_le_of_ne (EReal.coe_le_coe_iff.mp hs)
        fun h ↦ irrational_sqrt_two ⟨q, h.symm⟩
      exact ⟨(√2 + q) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hmem : c ∈ Icc (0 : ℝ) √2 :=
    hIoo ⟨h₀.trans_lt (EReal.coe_lt_coe_iff.mpr ((Real.sqrt_nonneg 2).trans_lt hc)), hcb⟩
  exact absurd hmem.2 (not_le.mpr hc)

namespace RectangularAutomaton

/-- One clock at one location: rate `1`, invariant `[0, 1]`, and a self-loop enabled at `1`
that resets the clock to `0`. -/
private def clock : RectangularAutomaton Unit Unit 1 where
  initial _ _ := {0}
  invariant _ _ := Icc 0 1
  flow _ _ := {1}
  source _ := ()
  target _ := ()
  guard _ _ := {1}
  resets _ := {0}
  resetTarget _ _ := {0}
  isRatInterval_initial _ _ := by simpa using isRatInterval_singleton 0
  isRatInterval_invariant _ _ := by simpa using isRatInterval_Icc 0 1
  isRatInterval_flow _ _ := by simpa using isRatInterval_singleton 1
  isClosed_flow _ _ := isClosed_singleton
  isRatInterval_guard _ _ := by simpa using isRatInterval_singleton 1
  isRatInterval_resetTarget _ _ := by simpa using isRatInterval_singleton 0

private noncomputable def onePoint : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

example : clock.IsTimed := by
  refine ⟨fun _ _ ↦ rfl, fun _ x hx y hy ↦ ?_, fun _ _ _ ↦ ⟨0, by simp [clock]⟩⟩
  ext i
  have hxi : x i = 0 := hx i
  have hyi : y i = 0 := hy i
  rw [hxi, hyi]

-- The flow is the same everywhere, so no edge has to reset anything.
example : clock.IsInitialized := fun _ _ h ↦ absurd rfl h

-- The self-loop takes the clock from `1` back to `0`.
example : clock.toClosedInvariantAutomaton.JumpStep () ((), onePoint) ((), 0) := by
  refine .step onePoint 0 (fun i ↦ ?_) ⟨fun _ ↦ rfl, fun i hi ↦ absurd (Subsingleton.elim i 0) ?_⟩
    (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [clock, onePoint]
  · simpa [clock] using hi

-- The reset target leaves no other post-jump value.
example : ¬ clock.toClosedInvariantAutomaton.JumpStep () ((), onePoint) ((), onePoint) := by
  intro step
  cases step with
  | step _ _ _ hr _ =>
    have h : onePoint 0 = 0 := hr.1 0
    simp [onePoint] at h

/-- A clock `x₀` and a stopwatch `x₁` that runs at `true` and is stopped at `false`. The edge
from `true` to `false` resets nothing. -/
private def stopping : RectangularAutomaton Bool Unit 2 where
  initial _ _ := {0}
  invariant _ _ := univ
  flow l i := if i = 0 ∨ l then {1} else {0}
  source _ := true
  target _ := false
  guard _ _ := univ
  resets _ := ∅
  resetTarget _ _ := univ
  isRatInterval_initial _ _ := by simpa using isRatInterval_singleton 0
  isRatInterval_invariant _ _ := isRatInterval_univ
  isRatInterval_flow l i := by
    by_cases h : i = 0 ∨ l
    · simpa [h] using isRatInterval_singleton 1
    · simpa [h] using isRatInterval_singleton 0
  isClosed_flow l i := by
    by_cases h : i = 0 ∨ l <;> simp [h]
  isRatInterval_guard _ _ := isRatInterval_univ
  isRatInterval_resetTarget _ _ := isRatInterval_univ

example : stopping.IsStopwatch 0 := fun _ ↦ .inr (by simp [stopping])

example : stopping.IsStopwatch 1 := fun l ↦ by cases l <;> simp [stopping]

-- The stopwatch's rate changes along the edge, which does not reset it.
example : ¬ stopping.IsInitialized := by
  intro h
  have h₁ := h () 1 (by simp [stopping])
  simp [stopping] at h₁

-- The jump keeps the values of both variables.
example (x : EuclideanSpace ℝ (Fin 2)) :
    stopping.toClosedInvariantAutomaton.JumpStep () (true, x) (false, x) :=
  .step x x (fun _ ↦ trivial) ⟨fun _ ↦ trivial, fun _ _ ↦ rfl⟩ (fun _ ↦ trivial)

example (x y : EuclideanSpace ℝ (Fin 2)) (hxy : x ≠ y) :
    ¬ stopping.toClosedInvariantAutomaton.JumpStep () (true, x) (false, y) := by
  intro step
  cases step with
  | step _ _ _ hr _ =>
    exact hxy (by ext i; exact (hr.2 i (by simp [stopping])).symm)

/-- The clock with rates in `[0, 1]` instead of exactly `1`. -/
private def lazy : RectangularAutomaton Unit Unit 1 :=
  { clock with
    flow := fun _ _ ↦ Icc 0 1
    isRatInterval_flow := fun _ _ ↦ by simpa using isRatInterval_Icc 0 1
    isClosed_flow := fun _ _ ↦ isClosed_Icc }

-- A rate that may vary in `[0, 1]` is neither fixed at `0` nor fixed at `1`.
example : ¬ lazy.IsStopwatch 0 := by
  intro h
  rcases h () with h | h <;> simp [lazy, Set.Icc_eq_singleton_iff] at h

example : ¬ lazy.IsTimed := by
  rintro ⟨h, -, -⟩
  have h₀ := h () 0
  simp [lazy, Set.Icc_eq_singleton_iff] at h₀

end RectangularAutomaton

end ControlTheory.Hybrid
