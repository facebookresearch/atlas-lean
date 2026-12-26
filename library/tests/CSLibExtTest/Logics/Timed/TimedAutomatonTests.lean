/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Timed.TimedAutomaton
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Basic

/-!
# Timed automaton example tests

Concrete automata over `Fin` types (one clock, except the two-clock
`partialResetTimer`) and a generic instance built from `Finite` instances,
exercising delays, discrete steps, guards-before-resets, nonconvex invariants,
negative constants, zero delays and the time-abstract view.
-/

@[expose] public section

namespace Cslib.Timed.TimedAutomatonTests

/-- The single clock of the one-clock example automata. -/
def x : Fin 1 := 0

/-- The zero valuation reads `0` at the single clock. -/
theorem zero_val : (ClockValuation.zero (Fin 1)).1 x = 0 := rfl

/-- Shifting the zero valuation reads the duration at the single clock. -/
theorem shift_val (d : NNReal) :
    ((ClockValuation.zero (Fin 1)).shift d).1 x = (d : ℝ) := by
  rw [ClockValuation.shift_apply, zero_val, zero_add]

/-- Resetting the only clock yields the zero valuation. -/
theorem reset_single_eq_zero (v : ClockValuation (Fin 1)) :
    v.reset {x} = ClockValuation.zero (Fin 1) := by
  refine ClockValuation.ext fun y => ?_
  have hy : y = x := Fin.eq_zero y
  subst hy
  rw [ClockValuation.reset_apply_mem _ _ _ (by simp)]
  rfl

/-- The nested `and`/`not` constraint has bound `3` at clock `1`. -/
theorem bound_and_not_at_one :
    (ClockConstraint.and (.le (0 : Fin 2) 2) (.not (.lt 1 3))).bound 1 = 3 := by
  decide

/-- The nested `and`/`not` constraint has bound `2` at clock `0`. -/
theorem bound_and_not_at_zero :
    (ClockConstraint.and (.le (0 : Fin 2) 2) (.not (.lt 1 3))).bound 0 = 2 := by
  decide

/-- A negative constant contributes bound `0`. -/
theorem bound_le_neg_at_zero :
    (ClockConstraint.le (0 : Fin 2) (-1)).bound 0 = 0 := by
  decide

/-- An absent clock contributes bound `0`. -/
theorem bound_le_absent_at_one :
    (ClockConstraint.le (0 : Fin 2) 5).bound 1 = 0 := by
  decide

/-- The `or` constraint takes the max bound `4` at clock `0`. -/
theorem bound_or :
    (ClockConstraint.or (.le (0 : Fin 2) 1) (.lt 0 4)).bound 0 = 4 := by
  decide

/-- The `tt` constraint has bound `0` at clock `0`. -/
theorem bound_tt :
    (ClockConstraint.tt : ClockConstraint (Fin 2)).bound 0 = 0 := by
  decide

/-- The `ff` constraint has bound `0` at clock `0`. -/
theorem bound_ff :
    (ClockConstraint.ff : ClockConstraint (Fin 2)).bound 0 = 0 := by
  decide

/-- A two-location timer: location `0` requires `x ≤ 2`, and the single edge fires
past `x ≥ 1`, resetting the clock. -/
def lightTimer : TimedAutomaton (Fin 2) (Fin 1) (Fin 1) where
  initial := {0}
  invariant := fun q => if q = 0 then ClockConstraint.le x 2 else ClockConstraint.tt
  Trans := fun q a g r q' =>
    q = 0 ∧ a = 0 ∧ g = ClockConstraint.ge x 1 ∧ r = {x} ∧ q' = 1
  ceil := fun _ => 2
  ceil_guard := by
    rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    decide
  ceil_invariant := by decide

/-- The invariant at location `0` is `x ≤ 2`. -/
theorem lightTimer_invariant_zero :
    lightTimer.invariant 0 = ClockConstraint.le x 2 := by
  show (if (0 : Fin 2) = 0 then ClockConstraint.le x 2
    else ClockConstraint.tt) = ClockConstraint.le x 2
  rw [ite_eq_left rfl]

/-- The invariant at location `1` is vacuous. -/
theorem lightTimer_invariant_one :
    lightTimer.invariant 1 = ClockConstraint.tt := by
  show (if (1 : Fin 2) = 0 then ClockConstraint.le x 2
    else ClockConstraint.tt) = ClockConstraint.tt
  rw [ite_eq_right (by decide)]

/-- The single edge of `lightTimer`. -/
theorem lightTimer_trans (q : Fin 2) (a : Fin 1) (g : ClockConstraint (Fin 1))
    (r : Set (Fin 1)) (q' : Fin 2) :
    lightTimer.Trans q a g r q' ↔
      (q = 0 ∧ a = 0 ∧ g = ClockConstraint.ge x 1 ∧ r = {x} ∧ q' = 1) :=
  Iff.rfl

/-- Location `0` with all clocks zero is an initial configuration. -/
theorem lightTimer_isInitial :
    TimedAutomaton.IsInitial lightTimer (0, ClockValuation.zero (Fin 1)) := by
  refine ⟨?_, rfl, ?_⟩
  · show (0 : Fin 2) ∈ ({0} : Set (Fin 2))
    simp
  · show (lightTimer.invariant 0).Sat (ClockValuation.zero (Fin 1))
    rw [lightTimer_invariant_zero]
    simp only [ClockConstraint.Sat]
    rw [zero_val]
    norm_num

/-- Location `1` with zero valuation is not initial: the location is noninitial. -/
theorem lightTimer_not_isInitial_one :
    ¬ TimedAutomaton.IsInitial lightTimer (1, ClockValuation.zero (Fin 1)) := by
  rintro ⟨hmem, -, -⟩
  have hfalse : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by decide
  exact hfalse hmem

/-- The initial location with a shifted valuation is not initial: nonzero. -/
theorem lightTimer_not_isInitial_shifted :
    ¬ TimedAutomaton.IsInitial lightTimer
      (0, (ClockValuation.zero (Fin 1)).shift 1) := by
  rintro ⟨-, heq, -⟩
  have h := congrArg (fun v : ClockValuation (Fin 1) => v.1 x) heq
  have hshift : ((ClockValuation.zero (Fin 1)).shift 1).1 x = ((1 : NNReal) : ℝ) :=
    shift_val 1
  rw [hshift, zero_val] at h
  norm_num at h

/-- A single-location timer whose invariant `x ≥ 1` excludes the zero valuation. -/
def geOneTimer : TimedAutomaton (Fin 1) (Fin 1) (Fin 1) where
  initial := {0}
  invariant := fun _ => ClockConstraint.ge x 1
  Trans := fun _ _ _ _ _ => False
  ceil := fun _ => 1
  ceil_guard := by
    rintro _ _ _ _ _ ⟨⟩
  ceil_invariant := by decide

/-- The zero valuation at the initial location is not initial: validity fails. -/
theorem geOneTimer_not_isInitial :
    ¬ TimedAutomaton.IsInitial geOneTimer (0, ClockValuation.zero (Fin 1)) := by
  rintro ⟨-, -, hvalid⟩
  have hsat : (ClockConstraint.ge x 1).Sat (ClockValuation.zero (Fin 1)) := hvalid
  rw [ClockConstraint.sat_ge, zero_val] at hsat
  norm_num at hsat

/-- The `x > 1` constraint holds after shifting to `x = 2`. -/
theorem sat_gt_two :
    (ClockConstraint.gt x 1).Sat ((ClockValuation.zero (Fin 1)).shift 2) := by
  rw [ClockConstraint.sat_gt, shift_val]
  norm_num

/-- The `x > 1` constraint fails at `x = 1`. -/
theorem sat_gt_one_not :
    ¬ (ClockConstraint.gt x 1).Sat ((ClockValuation.zero (Fin 1)).shift 1) := by
  rw [ClockConstraint.sat_gt, shift_val]
  norm_num

/-- Delaying `3/2` from the initial configuration preserves the invariant `x ≤ 2`. -/
theorem lightTimer_delay_three_halves :
    TimedAutomaton.Delay lightTimer (3 / 2) (0, ClockValuation.zero (Fin 1))
      (0, (ClockValuation.zero (Fin 1)).shift (3 / 2)) := by
  refine ⟨rfl, rfl, fun t ht => ?_⟩
  show (lightTimer.invariant 0).Sat ((ClockValuation.zero (Fin 1)).shift t)
  rw [lightTimer_invariant_zero]
  simp only [ClockConstraint.Sat]
  rw [ClockValuation.shift_apply, zero_val]
  have ht' : (t : ℝ) ≤ 3 / 2 := by
    have h : ((3 / 2 : NNReal) : ℝ) = 3 / 2 := by norm_num [NNReal.coe_div]
    rw [← h]
    exact_mod_cast ht
  push_cast
  linarith

/-- After the `3/2` delay the edge fires: the guard `x ≥ 1` holds and the clock
resets. -/
theorem lightTimer_step_after_delay (a : Fin 1) :
    TimedAutomaton.Step lightTimer a (0, (ClockValuation.zero (Fin 1)).shift (3 / 2))
      (1, ((ClockValuation.zero (Fin 1)).shift (3 / 2)).reset {x}) := by
  refine ⟨ClockConstraint.ge x 1, {x}, ?_, ?_, ?_, rfl, ?_⟩
  · rw [lightTimer_trans]
    exact ⟨rfl, Fin.eq_zero a, rfl, rfl, rfl⟩
  · show (lightTimer.invariant 0).Sat ((ClockValuation.zero (Fin 1)).shift (3 / 2))
    rw [lightTimer_invariant_zero]
    simp only [ClockConstraint.Sat]
    rw [ClockValuation.shift_apply, zero_val]
    norm_num [NNReal.coe_div]
  · show (ClockConstraint.ge x 1).Sat ((ClockValuation.zero (Fin 1)).shift (3 / 2))
    rw [ClockConstraint.sat_ge]
    rw [ClockValuation.shift_apply, zero_val]
    norm_num [NNReal.coe_div]
  · show (lightTimer.invariant 1).Sat
      (((ClockValuation.zero (Fin 1)).shift (3 / 2)).reset {x})
    rw [lightTimer_invariant_one]
    simp only [ClockConstraint.Sat]

/-- The full run: delay `3/2` from the initial state, then fire, landing at
location `1` with the clock at `0`. -/
theorem lightTimer_run_reaches_zero (a : Fin 1) :
    ∃ mid : TimedAutomaton.Config (Fin 2) (Fin 1),
      TimedAutomaton.Delay lightTimer (3 / 2) (0, ClockValuation.zero (Fin 1)) mid ∧
        TimedAutomaton.Step lightTimer a mid
          (1, ClockValuation.zero (Fin 1)) := by
  refine ⟨(0, (ClockValuation.zero (Fin 1)).shift (3 / 2)),
    lightTimer_delay_three_halves, ?_⟩
  have h := lightTimer_step_after_delay a
  rw [reset_single_eq_zero] at h
  exact h

/-- After a `1/2` delay the edge cannot fire: the guard `x ≥ 1` fails. -/
theorem lightTimer_no_step_after_half (a : Fin 1)
    (c' : TimedAutomaton.Config (Fin 2) (Fin 1)) :
    ¬TimedAutomaton.Step lightTimer a
      (0, (ClockValuation.zero (Fin 1)).shift (1 / 2)) c' := by
  rintro ⟨g, r, hTr, -, hguard, -, -⟩
  rw [lightTimer_trans] at hTr
  obtain ⟨-, -, rfl, -, -⟩ := hTr
  rw [ClockConstraint.sat_ge] at hguard
  rw [ClockValuation.shift_apply, zero_val] at hguard
  norm_num [NNReal.coe_div] at hguard

/-- No delay of `3` from the initial state: the invariant `x ≤ 2` fails at `t = 3`. -/
theorem lightTimer_no_delay_three (c' : TimedAutomaton.Config (Fin 2) (Fin 1)) :
    ¬TimedAutomaton.Delay lightTimer 3 (0, ClockValuation.zero (Fin 1)) c' := by
  rintro ⟨-, -, hmid⟩
  have h := hmid 3 le_rfl
  rw [lightTimer_invariant_zero] at h
  simp only [ClockConstraint.Sat] at h
  rw [ClockValuation.shift_apply, zero_val] at h
  norm_num [NNReal.coe_div] at h

/-- Guard `x = 1` with a full reset and vacuous invariants. -/
def eqOneTimer : TimedAutomaton (Fin 2) (Fin 1) (Fin 1) where
  initial := {0}
  invariant := fun _ => ClockConstraint.tt
  Trans := fun q a g r q' =>
    q = 0 ∧ a = 0 ∧ g = ClockConstraint.eq x 1 ∧ r = {x} ∧ q' = 1
  ceil := fun _ => 2
  ceil_guard := by
    rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    decide
  ceil_invariant := by decide

/-- All invariants of `eqOneTimer` are vacuous. -/
theorem eqOneTimer_invariant (q : Fin 2) :
    eqOneTimer.invariant q = ClockConstraint.tt := rfl

/-- The single edge of `eqOneTimer`. -/
theorem eqOneTimer_trans (q : Fin 2) (a : Fin 1) (g : ClockConstraint (Fin 1))
    (r : Set (Fin 1)) (q' : Fin 2) :
    eqOneTimer.Trans q a g r q' ↔
      (q = 0 ∧ a = 0 ∧ g = ClockConstraint.eq x 1 ∧ r = {x} ∧ q' = 1) :=
  Iff.rfl

/-- The `x = 1` edge fires from `x = 1`. -/
theorem eqOneTimer_fires_from_one (a : Fin 1) :
    TimedAutomaton.Step eqOneTimer a (0, (ClockValuation.zero (Fin 1)).shift 1)
      (1, ((ClockValuation.zero (Fin 1)).shift 1).reset {x}) := by
  refine ⟨ClockConstraint.eq x 1, {x}, ?_, ?_, ?_, rfl, ?_⟩
  · rw [eqOneTimer_trans]
    exact ⟨rfl, Fin.eq_zero a, rfl, rfl, rfl⟩
  · show (ClockConstraint.tt).Sat ((ClockValuation.zero (Fin 1)).shift 1)
    exact True.intro
  · show (ClockConstraint.eq x 1).Sat ((ClockValuation.zero (Fin 1)).shift 1)
    rw [ClockConstraint.sat_eq, shift_val]
    norm_num
  · show (ClockConstraint.tt).Sat
      (((ClockValuation.zero (Fin 1)).shift 1).reset {x})
    exact True.intro

/-- The valuation after shifting to `x = 1` and resetting reads zero at the clock. -/
theorem eqOneTimer_lands_at_zero :
    ((ClockValuation.zero (Fin 1)).shift 1).reset {x} =
      ClockValuation.zero (Fin 1) :=
  reset_single_eq_zero _

/-- The `x = 1` edge does not fire from `x = 0`. -/
theorem eqOneTimer_not_from_zero (a : Fin 1)
    (c' : TimedAutomaton.Config (Fin 2) (Fin 1)) :
    ¬TimedAutomaton.Step eqOneTimer a (0, ClockValuation.zero (Fin 1)) c' := by
  rintro ⟨g, r, hTr, -, hguard, -, -⟩
  rw [eqOneTimer_trans] at hTr
  obtain ⟨-, -, rfl, -, -⟩ := hTr
  rw [ClockConstraint.sat_eq, zero_val] at hguard
  norm_num at hguard

/-- Guard `x = 0` with a full reset and vacuous invariants. -/
def eqZeroTimer : TimedAutomaton (Fin 2) (Fin 1) (Fin 1) where
  initial := {0}
  invariant := fun _ => ClockConstraint.tt
  Trans := fun q a g r q' =>
    q = 0 ∧ a = 0 ∧ g = ClockConstraint.eq x 0 ∧ r = {x} ∧ q' = 1
  ceil := fun _ => 2
  ceil_guard := by
    rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    decide
  ceil_invariant := by decide

/-- The single edge of `eqZeroTimer`. -/
theorem eqZeroTimer_trans (q : Fin 2) (a : Fin 1) (g : ClockConstraint (Fin 1))
    (r : Set (Fin 1)) (q' : Fin 2) :
    eqZeroTimer.Trans q a g r q' ↔
      (q = 0 ∧ a = 0 ∧ g = ClockConstraint.eq x 0 ∧ r = {x} ∧ q' = 1) :=
  Iff.rfl

/-- The `x = 0` edge does not fire from `x = 1`: the edge's own reset cannot
enable its guard. -/
theorem eqZeroTimer_not_from_one (a : Fin 1)
    (c' : TimedAutomaton.Config (Fin 2) (Fin 1)) :
    ¬TimedAutomaton.Step eqZeroTimer a
      (0, (ClockValuation.zero (Fin 1)).shift 1) c' := by
  rintro ⟨g, r, hTr, -, hguard, -, -⟩
  rw [eqZeroTimer_trans] at hTr
  obtain ⟨-, -, rfl, -, -⟩ := hTr
  rw [ClockConstraint.sat_eq, shift_val] at hguard
  norm_num at hguard

/-- A single-location automaton with the nonconvex invariant `¬(1 ≤ x ∧ x ≤ 2)`
and no edges. -/
def nonconvexTimer : TimedAutomaton (Fin 1) (Fin 1) (Fin 1) where
  initial := {0}
  invariant := fun _ => ClockConstraint.not
    (ClockConstraint.and (ClockConstraint.ge x 1) (ClockConstraint.le x 2))
  Trans := fun _ _ _ _ _ => False
  ceil := fun _ => 2
  ceil_guard := by
    rintro _ _ _ _ _ ⟨⟩
  ceil_invariant := by decide

/-- The invariant of `nonconvexTimer`. -/
theorem nonconvexTimer_invariant (q : Fin 1) :
    nonconvexTimer.invariant q = ClockConstraint.not
      (ClockConstraint.and (ClockConstraint.ge x 1)
        (ClockConstraint.le x 2)) := rfl

/-- Both endpoints of the length-`3` delay satisfy the nonconvex invariant. -/
theorem nonconvex_endpoints_valid :
    (nonconvexTimer.invariant 0).Sat (ClockValuation.zero (Fin 1)) ∧
      (nonconvexTimer.invariant 0).Sat
        ((ClockValuation.zero (Fin 1)).shift 3) := by
  simp only [nonconvexTimer_invariant, ClockConstraint.Sat, ClockConstraint.sat_ge]
  constructor
  · intro h
    rw [zero_val] at h
    obtain ⟨h1, -⟩ := h
    norm_num [NNReal.coe_div] at h1
  · intro h
    rw [shift_val] at h
    obtain ⟨-, h2⟩ := h
    norm_num [NNReal.coe_div] at h2

/-- No delay of `3` from `x = 0`: the invariant fails at `t = 3/2`. -/
theorem nonconvex_no_delay_three
    (c' : TimedAutomaton.Config (Fin 1) (Fin 1)) :
    ¬TimedAutomaton.Delay nonconvexTimer 3 (0, ClockValuation.zero (Fin 1)) c' := by
  rintro ⟨-, -, hmid⟩
  have hle : (3 / 2 : NNReal) ≤ 3 := by
    rw [← NNReal.coe_le_coe]
    norm_num [NNReal.coe_div]
  have h := hmid (3 / 2) hle
  rw [nonconvexTimer_invariant] at h
  simp only [ClockConstraint.Sat, ClockConstraint.sat_ge] at h
  rw [shift_val] at h
  refine h ⟨?_, ?_⟩
  · norm_num [NNReal.coe_div]
  · norm_num [NNReal.coe_div]

/-- A delay of `1/2` from `x = 0` stays within the nonconvex invariant. -/
theorem nonconvex_delay_half :
    TimedAutomaton.Delay nonconvexTimer (1 / 2) (0, ClockValuation.zero (Fin 1))
      (0, (ClockValuation.zero (Fin 1)).shift (1 / 2)) := by
  refine ⟨rfl, rfl, fun t ht => ?_⟩
  show (nonconvexTimer.invariant 0).Sat ((ClockValuation.zero (Fin 1)).shift t)
  rw [nonconvexTimer_invariant]
  simp only [ClockConstraint.Sat, ClockConstraint.sat_ge]
  rw [ClockValuation.shift_apply, zero_val]
  intro h
  obtain ⟨h1, -⟩ := h
  have ht' : (t : ℝ) ≤ 1 / 2 := by
    have h' : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num [NNReal.coe_div]
    rw [← h']
    exact_mod_cast ht
  push_cast at h1
  linarith

/-- Guard `x ≥ -1` with a full reset and vacuous invariants. -/
def negGuardTimer : TimedAutomaton (Fin 2) (Fin 1) (Fin 1) where
  initial := {0}
  invariant := fun _ => ClockConstraint.tt
  Trans := fun q a g r q' =>
    q = 0 ∧ a = 0 ∧ g = ClockConstraint.ge x (-1) ∧ r = {x} ∧ q' = 1
  ceil := fun _ => 2
  ceil_guard := by
    rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    decide
  ceil_invariant := by decide

/-- The single edge of `negGuardTimer`. -/
theorem negGuardTimer_trans (q : Fin 2) (a : Fin 1) (g : ClockConstraint (Fin 1))
    (r : Set (Fin 1)) (q' : Fin 2) :
    negGuardTimer.Trans q a g r q' ↔
      (q = 0 ∧ a = 0 ∧ g = ClockConstraint.ge x (-1) ∧ r = {x} ∧ q' = 1) :=
  Iff.rfl

/-- The `x ≥ -1` edge fires from `x = 0`. -/
theorem negGuard_fires_from_zero (a : Fin 1) :
    TimedAutomaton.Step negGuardTimer a (0, ClockValuation.zero (Fin 1))
      (1, (ClockValuation.zero (Fin 1)).reset {x}) := by
  refine ⟨ClockConstraint.ge x (-1), {x}, ?_, ?_, ?_, rfl, ?_⟩
  · rw [negGuardTimer_trans]
    exact ⟨rfl, Fin.eq_zero a, rfl, rfl, rfl⟩
  · show (ClockConstraint.tt).Sat (ClockValuation.zero (Fin 1))
    exact True.intro
  · show (ClockConstraint.ge x (-1)).Sat (ClockValuation.zero (Fin 1))
    rw [ClockConstraint.sat_ge, zero_val]
    norm_num
  · show (ClockConstraint.tt).Sat ((ClockValuation.zero (Fin 1)).reset {x})
    exact True.intro

/-- The guard `x ≤ -1` never holds: valuations are nonnegative. -/
theorem sat_le_neg_never (v : ClockValuation (Fin 1)) :
    ¬(ClockConstraint.le x (-1)).Sat v := by
  simp only [ClockConstraint.Sat]
  intro h
  have h0 := v.2 x
  have hle : (0 : ℝ) ≤ ((-1 : Int) : ℝ) := le_trans h0 h
  norm_num at hle

/-- Location `0` with `x = 3`: violates the `x ≤ 2` invariant of `lightTimer`. -/
def badConfig : TimedAutomaton.Config (Fin 2) (Fin 1) :=
  (0, (ClockValuation.zero (Fin 1)).shift 3)

/-- `badConfig` violates its location invariant. -/
theorem badConfig_invalid : ¬TimedAutomaton.Valid lightTimer badConfig := by
  show ¬(lightTimer.invariant 0).Sat ((ClockValuation.zero (Fin 1)).shift 3)
  rw [lightTimer_invariant_zero]
  simp only [ClockConstraint.Sat]
  rw [shift_val]
  norm_num [NNReal.coe_div]

/-- From the valid initial configuration, the zero delay stays put. -/
theorem lightTimer_delay_zero_self :
    TimedAutomaton.Delay lightTimer 0 (0, ClockValuation.zero (Fin 1))
      (0, ClockValuation.zero (Fin 1)) := by
  obtain ⟨-, -, hvalid⟩ := lightTimer_isInitial
  exact TimedAutomaton.delay_zero_of_valid _ hvalid

/-- From the invalid configuration there is no zero delay. -/
theorem badConfig_no_delay_zero (c' : TimedAutomaton.Config (Fin 2) (Fin 1)) :
    ¬TimedAutomaton.Delay lightTimer 0 badConfig c' :=
  TimedAutomaton.not_delay_of_not_valid _ badConfig_invalid

/-- From the invalid configuration there is no delay of `1`. -/
theorem badConfig_no_delay_one (c' : TimedAutomaton.Config (Fin 2) (Fin 1)) :
    ¬TimedAutomaton.Delay lightTimer 1 badConfig c' :=
  TimedAutomaton.not_delay_of_not_valid _ badConfig_invalid

/-- From the invalid configuration there is no discrete step. -/
theorem badConfig_no_step (a : Fin 1)
    (c' : TimedAutomaton.Config (Fin 2) (Fin 1)) :
    ¬TimedAutomaton.Step lightTimer a badConfig c' :=
  fun h => badConfig_invalid (TimedAutomaton.step_valid_source _ h)

/-- The `3/2` delay as a time step of the abstract view. -/
theorem run_abstract_delay :
    (TimedAutomaton.toLTSAbstract lightTimer).Tr (0, ClockValuation.zero (Fin 1))
      (.inl ()) (0, (ClockValuation.zero (Fin 1)).shift (3 / 2)) := by
  rw [TimedAutomaton.toLTSAbstract_tr_inl]
  exact ⟨3 / 2, lightTimer_delay_three_halves⟩

/-- Firing as an action step of the abstract view. -/
theorem run_abstract_step (a : Fin 1) :
    (TimedAutomaton.toLTSAbstract lightTimer).Tr
      (0, (ClockValuation.zero (Fin 1)).shift (3 / 2)) (.inr a)
      (1, ((ClockValuation.zero (Fin 1)).shift (3 / 2)).reset {x}) := by
  rw [TimedAutomaton.toLTSAbstract_tr_inr]
  exact lightTimer_step_after_delay a

/-- The `3/2` delay with its concrete label in the LTS semantics. -/
theorem run_concrete_delay :
    (TimedAutomaton.toLTS lightTimer).Tr (0, ClockValuation.zero (Fin 1))
      (.inl (3 / 2)) (0, (ClockValuation.zero (Fin 1)).shift (3 / 2)) := by
  rw [TimedAutomaton.toLTS_tr_inl]
  exact lightTimer_delay_three_halves

/-- Firing with its concrete action label in the LTS semantics. -/
theorem run_concrete_step (a : Fin 1) :
    (TimedAutomaton.toLTS lightTimer).Tr
      (0, (ClockValuation.zero (Fin 1)).shift (3 / 2)) (.inr a)
      (1, ((ClockValuation.zero (Fin 1)).shift (3 / 2)).reset {x}) := by
  rw [TimedAutomaton.toLTS_tr_inr]
  exact lightTimer_step_after_delay a

/-- A two-location timer whose target invariant is `x ≤ 0` and whose single edge
has a vacuous guard and resets nothing. -/
def stuckTargetTimer : TimedAutomaton (Fin 2) (Fin 1) (Fin 1) where
  initial := {0}
  invariant := fun q => if q = 0 then ClockConstraint.tt else ClockConstraint.le x 0
  Trans := fun q a g r q' =>
    q = 0 ∧ a = 0 ∧ g = ClockConstraint.tt ∧ r = ∅ ∧ q' = 1
  ceil := fun _ => 2
  ceil_guard := by
    rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    decide
  ceil_invariant := by decide

/-- The source invariant of `stuckTargetTimer` is vacuous. -/
theorem stuckTargetTimer_invariant_zero :
    stuckTargetTimer.invariant 0 = ClockConstraint.tt := by
  show (if (0 : Fin 2) = 0 then ClockConstraint.tt
    else ClockConstraint.le x 0) = ClockConstraint.tt
  rw [ite_eq_left rfl]

/-- The target invariant of `stuckTargetTimer` is `x ≤ 0`. -/
theorem stuckTargetTimer_invariant_one :
    stuckTargetTimer.invariant 1 = ClockConstraint.le x 0 := by
  show (if (1 : Fin 2) = 0 then ClockConstraint.tt
    else ClockConstraint.le x 0) = ClockConstraint.le x 0
  rw [ite_eq_right (by decide)]

/-- The single edge of `stuckTargetTimer`. -/
theorem stuckTargetTimer_trans (q : Fin 2) (a : Fin 1) (g : ClockConstraint (Fin 1))
    (r : Set (Fin 1)) (q' : Fin 2) :
    stuckTargetTimer.Trans q a g r q' ↔
      (q = 0 ∧ a = 0 ∧ g = ClockConstraint.tt ∧ r = ∅ ∧ q' = 1) :=
  Iff.rfl

/-- From `x = 1` the source configuration is valid. -/
theorem stuckTargetTimer_source_valid :
    TimedAutomaton.Valid stuckTargetTimer
      (0, (ClockValuation.zero (Fin 1)).shift 1) := by
  show (stuckTargetTimer.invariant 0).Sat ((ClockValuation.zero (Fin 1)).shift 1)
  rw [stuckTargetTimer_invariant_zero]
  exact True.intro

/-- From `x = 1` no edge fires: the empty reset leaves `x = 1`, violating the
target invariant `x ≤ 0`. -/
theorem stuckTargetTimer_no_step_from_one (a : Fin 1)
    (c' : TimedAutomaton.Config (Fin 2) (Fin 1)) :
    ¬TimedAutomaton.Step stuckTargetTimer a
      (0, (ClockValuation.zero (Fin 1)).shift 1) c' := by
  rintro ⟨g, r, hTr, -, -, hreset, hvalid⟩
  rw [stuckTargetTimer_trans] at hTr
  obtain ⟨-, -, -, rfl, hq'⟩ := hTr
  have htarget : (stuckTargetTimer.invariant c'.1).Sat c'.2 := hvalid
  rw [hq', stuckTargetTimer_invariant_one] at htarget
  simp only [ClockConstraint.Sat] at htarget
  rw [hreset, ClockValuation.reset_empty, shift_val] at htarget
  norm_num at htarget

/-- Same shape as `stuckTargetTimer`, but the edge resets the clock. -/
def resetTargetTimer : TimedAutomaton (Fin 2) (Fin 1) (Fin 1) where
  initial := {0}
  invariant := fun q => if q = 0 then ClockConstraint.tt else ClockConstraint.le x 0
  Trans := fun q a g r q' =>
    q = 0 ∧ a = 0 ∧ g = ClockConstraint.tt ∧ r = {x} ∧ q' = 1
  ceil := fun _ => 2
  ceil_guard := by
    rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    decide
  ceil_invariant := by decide

/-- The source invariant of `resetTargetTimer` is vacuous. -/
theorem resetTargetTimer_invariant_zero :
    resetTargetTimer.invariant 0 = ClockConstraint.tt := by
  show (if (0 : Fin 2) = 0 then ClockConstraint.tt
    else ClockConstraint.le x 0) = ClockConstraint.tt
  rw [ite_eq_left rfl]

/-- The target invariant of `resetTargetTimer` is `x ≤ 0`. -/
theorem resetTargetTimer_invariant_one :
    resetTargetTimer.invariant 1 = ClockConstraint.le x 0 := by
  show (if (1 : Fin 2) = 0 then ClockConstraint.tt
    else ClockConstraint.le x 0) = ClockConstraint.le x 0
  rw [ite_eq_right (by decide)]

/-- The single edge of `resetTargetTimer`. -/
theorem resetTargetTimer_trans (q : Fin 2) (a : Fin 1) (g : ClockConstraint (Fin 1))
    (r : Set (Fin 1)) (q' : Fin 2) :
    resetTargetTimer.Trans q a g r q' ↔
      (q = 0 ∧ a = 0 ∧ g = ClockConstraint.tt ∧ r = {x} ∧ q' = 1) :=
  Iff.rfl

/-- From `x = 1` the edge fires: the reset re-establishes `x ≤ 0`. -/
theorem resetTargetTimer_step_from_one (a : Fin 1) :
    TimedAutomaton.Step resetTargetTimer a (0, (ClockValuation.zero (Fin 1)).shift 1)
      (1, ((ClockValuation.zero (Fin 1)).shift 1).reset {x}) := by
  refine ⟨ClockConstraint.tt, {x}, ?_, ?_, ?_, rfl, ?_⟩
  · rw [resetTargetTimer_trans]
    exact ⟨rfl, Fin.eq_zero a, rfl, rfl, rfl⟩
  · show (resetTargetTimer.invariant 0).Sat ((ClockValuation.zero (Fin 1)).shift 1)
    rw [resetTargetTimer_invariant_zero]
    exact True.intro
  · show (ClockConstraint.tt).Sat ((ClockValuation.zero (Fin 1)).shift 1)
    exact True.intro
  · show (resetTargetTimer.invariant 1).Sat
      (((ClockValuation.zero (Fin 1)).shift 1).reset {x})
    rw [resetTargetTimer_invariant_one]
    simp only [ClockConstraint.Sat]
    rw [ClockValuation.reset_apply_mem _ _ _ (by simp)]
    norm_num

/-- The valuation after shifting to `x = 1` and resetting reads zero at the clock. -/
theorem resetTargetTimer_lands_at_zero :
    ((ClockValuation.zero (Fin 1)).shift 1).reset {x} =
      ClockValuation.zero (Fin 1) :=
  reset_single_eq_zero _

/-- The valuation reading `3` at clock `0` and `4` at clock `1`. -/
def threeFour : ClockValuation (Fin 2) :=
  ⟨fun i => if i = 0 then 3 else 4, fun i => by
    show 0 ≤ (if i = 0 then (3 : ℝ) else (4 : ℝ))
    by_cases h : i = 0
    · rw [ite_eq_left h]; norm_num
    · rw [ite_eq_right h]; norm_num⟩

/-- `threeFour` reads `3` at clock `0`. -/
theorem threeFour_zero : threeFour.1 0 = 3 := by
  show (if (0 : Fin 2) = 0 then (3 : ℝ) else (4 : ℝ)) = 3
  rw [ite_eq_left rfl]

/-- `threeFour` reads `4` at clock `1`. -/
theorem threeFour_one : threeFour.1 1 = 4 := by
  show (if (1 : Fin 2) = 0 then (3 : ℝ) else (4 : ℝ)) = 4
  rw [ite_eq_right (by decide)]

/-- A two-clock timer with one vacuous edge resetting only clock `0`. -/
def partialResetTimer : TimedAutomaton (Fin 2) (Fin 1) (Fin 2) where
  initial := {0}
  invariant := fun _ => ClockConstraint.tt
  Trans := fun q a g r q' =>
    q = 0 ∧ a = 0 ∧ g = ClockConstraint.tt ∧ r = {0} ∧ q' = 1
  ceil := fun _ => 2
  ceil_guard := by
    rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    decide
  ceil_invariant := by decide

/-- The single edge of `partialResetTimer`. -/
theorem partialResetTimer_trans (q : Fin 2) (a : Fin 1) (g : ClockConstraint (Fin 2))
    (r : Set (Fin 2)) (q' : Fin 2) :
    partialResetTimer.Trans q a g r q' ↔
      (q = 0 ∧ a = 0 ∧ g = ClockConstraint.tt ∧ r = {0} ∧ q' = 1) :=
  Iff.rfl

/-- The edge fires from `(3, 4)`, resetting only clock `0`. -/
theorem partialResetTimer_step (a : Fin 1) :
    TimedAutomaton.Step partialResetTimer a (0, threeFour)
      (1, threeFour.reset {0}) := by
  refine ⟨ClockConstraint.tt, {0}, ?_, ?_, ?_, rfl, ?_⟩
  · rw [partialResetTimer_trans]
    exact ⟨rfl, Fin.eq_zero a, rfl, rfl, rfl⟩
  · show (ClockConstraint.tt).Sat threeFour
    exact True.intro
  · show (ClockConstraint.tt).Sat threeFour
    exact True.intro
  · show (ClockConstraint.tt).Sat (threeFour.reset {0})
    exact True.intro

/-- After the step, clock `0` reads `0` while clock `1` still reads `4`. -/
theorem partialResetTimer_values :
    (threeFour.reset {0}).1 0 = 0 ∧ (threeFour.reset {0}).1 1 = 4 := by
  have hmem : (0 : Fin 2) ∈ ({0} : Set (Fin 2)) := by simp
  have hnot : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by
    simp only [Set.mem_singleton_iff]
    decide
  refine ⟨?_, ?_⟩
  · exact ClockValuation.reset_apply_mem _ _ _ hmem
  · rw [ClockValuation.reset_apply_notMem _ _ _ hnot]
    exact threeFour_one

/-- A single-location timer with invariant `x < 2` and no edges. -/
def endpointTimer : TimedAutomaton (Fin 1) (Fin 1) (Fin 1) where
  initial := {0}
  invariant := fun _ => ClockConstraint.lt x 2
  Trans := fun _ _ _ _ _ => False
  ceil := fun _ => 2
  ceil_guard := by
    rintro _ _ _ _ _ ⟨⟩
  ceil_invariant := by decide

/-- The invariant of `endpointTimer`. -/
theorem endpointTimer_invariant (q : Fin 1) :
    endpointTimer.invariant q = ClockConstraint.lt x 2 := rfl

/-- No delay of `2` from `x = 0`: the endpoint `t = 2` violates `x < 2`. -/
theorem endpointTimer_no_delay_two
    (c' : TimedAutomaton.Config (Fin 1) (Fin 1)) :
    ¬TimedAutomaton.Delay endpointTimer 2 (0, ClockValuation.zero (Fin 1)) c' := by
  rintro ⟨-, -, hmid⟩
  have h := hmid 2 le_rfl
  rw [endpointTimer_invariant] at h
  simp only [ClockConstraint.Sat] at h
  rw [shift_val] at h
  norm_num at h

/-- A delay of `3/2` from `x = 0` stays within `x < 2`. -/
theorem endpointTimer_delay_three_halves :
    TimedAutomaton.Delay endpointTimer (3 / 2) (0, ClockValuation.zero (Fin 1))
      (0, (ClockValuation.zero (Fin 1)).shift (3 / 2)) := by
  refine ⟨rfl, rfl, fun t ht => ?_⟩
  show (endpointTimer.invariant 0).Sat ((ClockValuation.zero (Fin 1)).shift t)
  rw [endpointTimer_invariant]
  simp only [ClockConstraint.Sat]
  rw [ClockValuation.shift_apply, zero_val]
  have ht' : (t : ℝ) ≤ 3 / 2 := by
    have h : ((3 / 2 : NNReal) : ℝ) = 3 / 2 := by norm_num [NNReal.coe_div]
    rw [← h]
    exact_mod_cast ht
  push_cast
  linarith

/-- Instantiates the interface from `Finite` instances and decidable clock
equality alone, no enumeration chosen. -/
def genericFiniteAutomaton {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] : TimedAutomaton Loc Act Clock where
  initial := ∅
  invariant := fun _ => ClockConstraint.tt
  Trans := fun _ _ _ _ _ => False
  ceil := fun _ => 0
  ceil_guard := by
    rintro _ _ _ _ _ ⟨⟩
  ceil_invariant := by
    intro _ _
    exact Nat.zero_le 0

#print axioms zero_val
#print axioms shift_val
#print axioms reset_single_eq_zero
#print axioms bound_and_not_at_one
#print axioms bound_and_not_at_zero
#print axioms bound_le_neg_at_zero
#print axioms bound_le_absent_at_one
#print axioms bound_or
#print axioms bound_tt
#print axioms bound_ff
#print axioms lightTimer_invariant_zero
#print axioms lightTimer_invariant_one
#print axioms lightTimer_trans
#print axioms lightTimer_isInitial
#print axioms lightTimer_not_isInitial_one
#print axioms lightTimer_not_isInitial_shifted
#print axioms geOneTimer
#print axioms geOneTimer_not_isInitial
#print axioms sat_gt_two
#print axioms sat_gt_one_not
#print axioms lightTimer_delay_three_halves
#print axioms lightTimer_step_after_delay
#print axioms lightTimer_run_reaches_zero
#print axioms lightTimer_no_step_after_half
#print axioms lightTimer_no_delay_three
#print axioms eqOneTimer_invariant
#print axioms eqOneTimer_trans
#print axioms eqOneTimer_fires_from_one
#print axioms eqOneTimer_lands_at_zero
#print axioms eqOneTimer_not_from_zero
#print axioms eqZeroTimer_trans
#print axioms eqZeroTimer_not_from_one
#print axioms nonconvexTimer_invariant
#print axioms nonconvex_endpoints_valid
#print axioms nonconvex_no_delay_three
#print axioms nonconvex_delay_half
#print axioms negGuardTimer_trans
#print axioms negGuard_fires_from_zero
#print axioms sat_le_neg_never
#print axioms badConfig_invalid
#print axioms lightTimer_delay_zero_self
#print axioms badConfig_no_delay_zero
#print axioms badConfig_no_delay_one
#print axioms badConfig_no_step
#print axioms run_abstract_delay
#print axioms run_abstract_step
#print axioms run_concrete_delay
#print axioms run_concrete_step
#print axioms stuckTargetTimer_invariant_zero
#print axioms stuckTargetTimer_invariant_one
#print axioms stuckTargetTimer_trans
#print axioms stuckTargetTimer_source_valid
#print axioms stuckTargetTimer_no_step_from_one
#print axioms resetTargetTimer_invariant_zero
#print axioms resetTargetTimer_invariant_one
#print axioms resetTargetTimer_trans
#print axioms resetTargetTimer_step_from_one
#print axioms resetTargetTimer_lands_at_zero
#print axioms threeFour_zero
#print axioms threeFour_one
#print axioms partialResetTimer_trans
#print axioms partialResetTimer_step
#print axioms partialResetTimer_values
#print axioms endpointTimer_invariant
#print axioms endpointTimer_no_delay_two
#print axioms endpointTimer_delay_three_halves

end Cslib.Timed.TimedAutomatonTests
