/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PseudodeterministicSearch
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

open Cslib.Complexity

-- No output requirement on an unsolvable instance.
example (A : List Bool → PMF (List Bool)) : IsPseudodeterministic (fun _ _ => false) A := by
  rintro x ⟨y, hy⟩
  cases hy

private noncomputable def twoWords (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : PMF (List Bool) :=
  PMF.ofFinset (fun y => if y = [] then ENNReal.ofReal p else
    if y = [true] then ENNReal.ofReal (1 - p) else 0) {[], [true]}
    (by simp [← ENNReal.ofReal_add hp (sub_nonneg.mpr hp')])
    (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp [hy.1, hy.2])

-- The threshold is inclusive, even if the other output is invalid.
example : IsPseudodeterministic (fun _ y => y.isEmpty)
    (fun _ => twoWords (2 / 3) (by norm_num) (by norm_num)) := by
  intro x _
  refine ⟨[], rfl, ?_⟩
  simp [twoWords, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 / 3 by norm_num)]

-- Always returning a valid answer is not enough when two answers split the mass equally.
example : ¬ IsPseudodeterministic (fun _ _ => true)
    (fun _ => twoWords (1 / 2) (by norm_num) (by norm_num)) := by
  intro h
  obtain ⟨y, _, hy⟩ := h [] ⟨[], rfl⟩
  simp only [twoWords, PMF.ofFinset_apply] at hy
  split_ifs at hy <;> norm_num [ENNReal.toReal_ofReal'] at hy

-- Ignore both tapes and halt without writing any output.
private def silent : Cslib.Turing.RandomTapeTM 0 1 where
  start := 0
  transition _ _ _ := ⟨0, fun _ => (none, 0), none, none⟩
  readOnly _ _ _ := rfl

private theorem silent_time : silent.RunsInTime (fun _ => 1) := by
  intro x r
  rw [Cslib.Turing.RandomTapeTM.run_eq_iterate]
  rfl

private theorem silent_output (x : List Bool) (r : ℤ → Bool) :
    (silent.run x r 1).output = [] := by
  rw [Cslib.Turing.RandomTapeTM.run_eq_iterate]
  rfl

example : IsPseudodeterministicPolyTime (fun _ y => y.isEmpty) silent := by
  have h : silent.IsPPT := ⟨1, by simpa [Cslib.Turing.RandomTapeTM.RunsInTime] using silent_time⟩
  refine ⟨h, fun x _ => ⟨[], rfl, ?_⟩⟩
  rw [silent.outputLaw_apply h silent_time]
  norm_num [silent_output]

-- A point mass on the unique answer passes the law test, but cannot substitute for the
-- output of the machine: it returns the empty word even on the input [true].
example : IsPseudodeterministic (fun x y => x == y) (fun x => PMF.pure x) ∧
    ¬ IsPseudodeterministicPolyTime (fun x y => x == y) silent := by
  constructor
  · intro x _
    refine ⟨x, by simp, ?_⟩
    norm_num [PMF.pure_apply_self]
  · rintro ⟨h, hs⟩
    obtain ⟨y, hy, hprob⟩ := hs [true] ⟨[true], rfl⟩
    have he : [true] = y := eq_of_beq hy
    rw [← he, silent.outputLaw_apply h silent_time] at hprob
    norm_num [silent_output] at hprob
