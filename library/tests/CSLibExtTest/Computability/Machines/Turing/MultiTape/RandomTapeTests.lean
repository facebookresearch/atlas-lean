/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.MonteCarlo
import Mathlib.Probability.Independence.InfinitePi

/-! # One-step machines and rereading a cell of the random tape -/

open Turing Cslib.Turing Cslib.Turing.RandomTapeTM MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace CSLibExtTest.RandomTapeTM

-- One transition: look at the random cell, optionally emit a bit, and halt.
private def single (emit : Option Bool → Option Bool) : RandomTapeTM 0 1 where
  start := 0
  transition _ _ w := ⟨0, fun _ ↦ (none, 0), emit (w 0), none⟩
  readOnly _ _ _ := rfl

private theorem single_time (emit) : (single emit).RunsInTime (fun _ ↦ 1) := by
  intro x r
  rw [run_eq_iterate]; rfl

private theorem single_ppt (emit) : (single emit).IsPPT := by
  exact ⟨1, by simpa [RunsInTime] using single_time emit⟩

private theorem single_output (emit) (x : List Bool) (r : ℤ → Bool) :
    ((single emit).run x r 1).output = (emit (some (r 0))).toList := by
  rw [run_eq_iterate]
  simp [single, Cslib.Turing.MultiTapeTM.stepWith, Cfg.workTapeSymbols, loadTape]

private theorem single_outcome (emit) (x : List Bool) (r : ℤ → Bool) :
    (single emit).outcome x r = some (1, (emit (some (r 0))).toList) := by
  have h : ∃ t, ((single emit).run x r t).Halted := ⟨1, single_time emit x r⟩
  have ht : Nat.find h = 1 := by
    refine (Nat.find_eq_iff h).mpr ⟨single_time emit x r, ?_⟩
    intro t hlt
    rw [show t = 0 by omega, run_eq_iterate]
    exact Option.some_ne_none _
  rw [outcome, dite_eq_left h, ht, single_output]

-- A constant one-bit answer is Las Vegas and meets all three polynomial-time criteria.
example (b : Bool) : (single (fun _ ↦ some b)).IsLasVegas (fun _ ↦ [b]) := by
  intro x
  simp [single_outcome, lintegral_const]

example (b : Bool) (side : Option Bool) : (fun _ ↦ b) ∈ monteCarloClass side := by
  refine ⟨0, 1, single (fun _ ↦ some b), single_ppt _, ⟨_, single_time _⟩, 1, ?_, le_rfl, ?_⟩
  · cases side <;> norm_num
  · intro x
    simp [single_outcome]

-- Finishing within the budget does not make an empty output a decision.
example (side : Option Bool) :
    ¬(single (fun _ ↦ none)).MonteCarloDecides (fun _ ↦ false) side := by
  rintro ⟨_, p, _, _, h⟩
  obtain ⟨t, b, he⟩ := (h []).1 (fun _ ↦ false)
  simp [single_outcome] at he

-- Never returning an answer cannot satisfy the finite expectation requirement.
private def loop : RandomTapeTM 0 1 where
  start := 0
  transition q _ _ := ⟨0, fun _ ↦ (none, 0), none, some q⟩
  readOnly _ _ _ := rfl

example (f) : ¬loop.IsLasVegas f := by
  have running (r : ℤ → Bool) (t : ℕ) : (loop.run [] r t).state = some 0 := by
    rw [run_eq_iterate]
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Cslib.Turing.MultiTapeTM.stepWith, ih]
      rfl
  have diverges (r : ℤ → Bool) : loop.outcome [] r = none := by
    simp [outcome, Cfg.Halted, running]
  intro h
  have ht := (h []).2
  simp [diverges, lintegral_const] at ht

-- The empty word also takes one transition: it cannot satisfy a zero deadline there.
example (emit) {T : ℕ → ℕ} (h : T 0 = 0) : ¬ (single emit).RunsInTime T := by
  intro ht
  have hh := ht [] (fun _ ↦ false)
  simp only [List.length_nil, h, run_eq_iterate] at hh
  change some (0 : Fin 1) = none at hh
  cases hh

-- A deterministic machine ignores the tape. Its unique output has full mass.
example (x : List Bool) : (single (fun _ ↦ some true)).outputLaw (single_ppt _) x [true] = 1 := by
  rw [outputLaw_apply _ _ (single_time _)]
  simp [single_output]

-- A genuinely random machine: either one-letter word has mass exactly one half, on any input.
private theorem single_fair (x : List Bool) (b : Bool) :
    (single id).outputLaw (single_ppt id) x [b] = (2 : ℝ≥0∞)⁻¹ := by
  rw [outputLaw_apply _ _ (single_time _)]
  have he : {r : ℤ → Bool | ((single id).run x r 1).output = [b]} =
      (fun r : ℤ → Bool ↦ r 0) ⁻¹' {b} := by ext; simp [single_output]
  rw [he, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b), tapeLaw,
    Measure.infinitePi_map_eval]
  cases b <;> simp <;> norm_num [unitInterval.toNNReal, unitInterval.symm] <;>
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) = _ <;> norm_num

private theorem fair_success (x : List Bool) (b : Bool) :
    tapeLaw.real {r | ((single id).outcome x r).map Prod.snd = some [b]} = 1 / 2 := by
  have h := single_fair x b
  rw [outputLaw_apply _ _ (single_time _)] at h
  simp only [single_output] at h
  simp only [measureReal_def, single_outcome, Option.map_some, Option.some.injEq, h]
  norm_num

-- On the all-yes language a fair guess meets the RP criterion but not the coRP criterion.
example : (single id).MonteCarloDecides (fun _ ↦ true) (some false) := by
  refine ⟨⟨_, single_time _⟩, 1 / 2, by norm_num, by norm_num, fun x ↦ ?_⟩
  exact ⟨fun r ↦ ⟨1, r 0, single_outcome id x r⟩, by simp, (fair_success x true).ge⟩

example : ¬(single id).MonteCarloDecides (fun _ ↦ true) (some true) := by
  rintro ⟨_, p, _, _, h⟩
  have he := (h []).2.1 rfl (fun _ ↦ false)
  simp [single_outcome] at he

-- Exactly one half is not enough for two-sided error.
example (L) : ¬(single id).MonteCarloDecides L none := by
  rintro ⟨_, p, hp, _, h⟩
  exact (not_lt_of_ge ((h []).2.2.trans_eq (fair_success [] (L [])))) hp

-- Independence is indexed by cells, not by the times at which they are read.
example : iIndepFun (fun i : ℤ ↦ fun r : ℤ → Bool ↦ r i) tapeLaw :=
  iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)

-- Move right, then left, then halt. Each transition copies the current random bit to output.
private def reread : RandomTapeTM 0 3 where
  start := 0
  transition q _ w := ⟨0, fun _ ↦ (none, if q = 0 then 1 else -1), w 0,
    if q = 0 then some 1 else if q = 1 then some 2 else none⟩
  readOnly _ _ _ := rfl

example (x : List Bool) (r : ℤ → Bool) :
    (reread.run x r 3).output = [r 0, r 1, r 0] := by
  rw [run_eq_iterate]
  simp [Function.iterate_succ_apply, Cslib.Turing.MultiTapeTM.stepWith, reread, Cfg.workTapeSymbols,
    loadTape, Action.apply]

end CSLibExtTest.RandomTapeTM
