/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.RewardAutomaton

namespace RewardAutomatonTest

open Cslib.Automata

private def parallel : RewardAutomaton Bool Unit :=
  ⟨(), {((), false, 0, ()), ((), false, 3, ())}⟩

private def zeroOnly : RewardAutomaton Bool Unit :=
  ⟨(), {((), false, 0, ())}⟩

example : parallel.quantLang [] = ↑(0 : ℕ) := parallel.quantLang_nil

-- Both rewards occur for the very same state sequence.
private theorem parallel_values : parallel.runValues [false] = {0, 3} := by
  ext k
  rw [RewardAutomaton.mem_runValues]
  constructor
  · rintro ⟨s, r, h, rfl⟩
    have step := h.2 0
    simpa [parallel, Fin.sum_univ_one] using step
  · intro hk
    refine ⟨fun _ ↦ (), fun _ ↦ k, ⟨rfl, ?_⟩, by simp⟩
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simpa [parallel] using hk

example : parallel.quantLang [false] = ↑(3 : ℕ) := by
  rw [RewardAutomaton.quantLang, parallel_values]
  simp

-- A run with zero reward is strictly better than no run.
example : zeroOnly.quantLang [true] = ⊥ ∧ ⊥ < zeroOnly.quantLang [false] := by
  constructor
  · rw [RewardAutomaton.quantLang_eq_bot_iff]
    rintro ⟨s, r, h⟩
    have step := h.2 0
    simp [zeroOnly] at step
  · have h : zeroOnly.IsRun [false] (fun _ ↦ ()) (fun _ ↦ 0) := by
      refine ⟨rfl, fun i ↦ ?_⟩
      rw [Fin.eq_zero i]
      simp [zeroOnly]
    exact (WithBot.bot_lt_coe _).trans_le
      (Finset.le_max (zeroOnly.mem_runValues.mpr ⟨_, _, h, rfl⟩))

-- The two automata read the same words, but containment holds in only one direction.
example : zeroOnly.Contained parallel ∧ ¬ parallel.Contained zeroOnly := by
  constructor
  · apply (zeroOnly.contained_iff parallel).mpr
    intro w s r h
    refine ⟨s, r, ⟨h.1, fun i ↦ ?_⟩, le_rfl⟩
    exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp (h.2 i)))
  · intro hc
    have h : 3 ∈ parallel.runValues [false] := by simp [parallel_values]
    obtain ⟨s, r, hr, he⟩ := parallel.mem_runValues.mp h
    obtain ⟨t, u, hu, hle⟩ := (parallel.contained_iff zeroOnly).mp hc _ _ _ hr
    have step := hu.2 0
    simp [zeroOnly] at step
    rw [he] at hle
    change 3 ≤ ∑ i : Fin 1, u i at hle
    rw [Fin.sum_univ_one, step] at hle
    exact absurd hle (by decide)

open FunctionalWeighted

private def marked : MeasureAutomaton .sum Bool true Bool where
  init := false
  final := {true}
  trans := {(false, false, false), (false, true, true)}
  weight t := if t.val.2.1 then 2 else 1
  source_not_final := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp
  target_final_iff := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp

-- The marked machine and its conversion agree on a word ending in the marker.
example : marked.quantLang [false, true] =
    WithBot.map (Nat.cast : ℕ → ℚ) (marked.toRewardAutomaton.quantLang [false, true]) := by
  apply marked.quantLang_toRewardAutomaton _ 1 rfl rfl
  intro t
  change 0 ≤ if t.val.2.1 then (2 : ℤ) else 1
  split <;> decide

-- An unmarked prefix is a valid word after conversion and earns one.
example : 1 ∈ marked.toRewardAutomaton.runValues [false] := by
  apply marked.toRewardAutomaton.mem_runValues.mpr
  refine ⟨fun _ ↦ false, fun _ ↦ 1, ⟨rfl, ?_⟩, by simp⟩
  intro i
  rw [Fin.eq_zero i]
  simp only [WeightedAutomaton.toRewardAutomaton, Finset.mem_image, Finset.mem_attach, true_and]
  exact ⟨⟨(false, false, false), by simp [marked]⟩, rfl⟩

end RewardAutomatonTest
