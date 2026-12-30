/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.DelayBlocks

/-! Examples and checks for `CSLibExt.Computability.Automata.DelayBlocks`.

An ADB with one location, which starts and accepts, delays `0` and `1`, output transitions for
every symbol with these delays, and a tick transition. -/

namespace CSLibExtTest.Computability.Automata.DelayBlocks

open Cslib.Automata Cslib.Automata.ADBLabel Cslib.Automata.AutomatonWithDelayBlocks

/-- The one-location ADB over the symbols `Bool` with delays `0` and `1`. -/
private def loop : AutomatonWithDelayBlocks Unit Bool where
  delays := {0, 1}
  start := ()
  accepting := Set.univ
  outTrans _ _ t := if t ∈ ({0, 1} : Finset ℕ) then Set.univ else ∅
  epsTrans _ := ∅
  tickTrans _ := Set.univ
  outTrans_of_not_mem _ _ t ht := by simp only [ht, ite_false]

private theorem loop_path (αs : List (ADBLabel Bool))
    (hαs : ∀ σ t, out σ t ∈ αs → t ∈ ({0, 1} : Finset ℕ))
    (hεs : eps ∉ αs) : loop.Path () αs () := by
  induction αs with
  | nil => exact (path_nil _ _ _).mpr rfl
  | cons α αs ih =>
    rw [path_cons]
    refine ⟨(), ?_, ih (fun σ t h => hαs σ t (List.mem_cons_of_mem _ h))
      (fun h => hεs (List.mem_cons_of_mem _ h))⟩
    rw [step_iff]
    cases α with
    | eps => exact absurd List.mem_cons_self hεs
    | tick => exact Set.mem_univ _
    | out σ t =>
      change () ∈ (if t ∈ ({0, 1} : Finset ℕ) then Set.univ else ∅ : Set Unit)
      simp only [hαs σ t List.mem_cons_self, ite_true]
      exact Set.mem_univ _

/-- A symbol output with delay `1` is overtaken by a symbol output later with delay `0`: the run
`out true 1, out false 0` generates the timed word `(false, 0) (true, 1)`. -/
example : [(false, 0), (true, 1)] ∈ loop.timedLanguage := by
  rw [mem_timedLanguage_iff]
  refine ⟨[out true 1, out false 0], (isGeneratingRun_iff _ _).mpr ⟨(), ?_, Set.mem_univ _⟩, ?_⟩
  · exact loop_path _ (by simp) (by simp)
  · rw [outword_eq, outputsFrom_out, outputsFrom_out, outputsFrom_nil]
    rw [List.mergeSort_pair]
    decide

/-- Its untimed word is `false true`, the reverse of the order in which the run produced the two
symbols. -/
example : [false, true] ∈ loop.untimedLanguage := by
  rw [mem_untimedLanguage_iff]
  refine ⟨[(false, 0), (true, 1)], ?_, by rw [untime_eq_map]; rfl⟩
  rw [mem_timedLanguage_iff]
  refine ⟨[out true 1, out false 0], (isGeneratingRun_iff _ _).mpr ⟨(), ?_, Set.mem_univ _⟩, ?_⟩
  · exact loop_path _ (by simp) (by simp)
  · rw [outword_eq, outputsFrom_out, outputsFrom_out, outputsFrom_nil]
    rw [List.mergeSort_pair]
    decide

/-- A tick between two outputs with delay `0` moves the second one to time `1`: the run
`out true 0, tick, out false 0` generates `(true, 0) (false, 1)`. -/
example : [(true, 0), (false, 1)] ∈ loop.timedLanguage := by
  rw [mem_timedLanguage_iff]
  refine ⟨[out true 0, tick, out false 0],
    (isGeneratingRun_iff _ _).mpr ⟨(), ?_, Set.mem_univ _⟩, ?_⟩
  · exact loop_path _ (by simp) (by simp)
  · rw [outword_eq, outputsFrom_out, outputsFrom_tick, outputsFrom_out, outputsFrom_nil]
    exact List.mergeSort_of_pairwise (by simp)

/-- Two symbols with equal times keep the order in which the run produced them: the run
`out true 0, out false 0` generates `(true, 0) (false, 0)`. -/
example : outword [out true 0, out false 0] = [(true, 0), (false, 0)] := by
  rw [outword_eq, outputsFrom_out, outputsFrom_out, outputsFrom_nil, List.mergeSort_pair]
  decide

/-- Every word that an ADB generates is a timed word. -/
example (w : List (Bool × ℕ)) (hw : w ∈ loop.timedLanguage) : IsTimedWord w :=
  isTimedWord_of_mem_timedLanguage loop hw

end CSLibExtTest.Computability.Automata.DelayBlocks
