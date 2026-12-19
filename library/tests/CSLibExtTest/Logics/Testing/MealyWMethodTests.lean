/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.CharacterizationSet
import CSLibExt.Logics.Testing.MealyFaultDomain
import CSLibExt.Logics.Testing.MealyWMethod

/-! # Regression tests for the Mealy-machine W-method -/

set_option autoImplicit false

namespace CSLibExtTest.Logics.Testing.MealyWMethod

open Cslib.Automata MealyMachine

private theorem output_nil {Q I O : Type*} (M : MealyMachine Q I O) (q : Q) :
    M.runOut q [] = [] :=
  List.length_eq_zero_iff.mp (M.length_runOut q [])

private theorem state_nil {Q I O : Type*} (M : MealyMachine Q I O) (q : Q) :
    M.runState q [] = q := by
  rw [← M.seq_runState_eq, SequentialTransducer.runState_nil]

private def zeroOutput : MealyMachine Unit Unit Bool where
  start := ()
  step _ _ := ((), false)

private def delayed : MealyMachine Bool Unit Bool where
  start := false
  step q _ := (true, q)

-- With n = 1, m = 2 and P = W = {ε}, length one is insufficient.
example : (∀ u : List Unit, u.length ≤ 1 →
    delayed.runOut delayed.start u = zeroOutput.runOut zeroOutput.start u) ∧
    delayed.runOut delayed.start [(), ()] ≠ zeroOutput.runOut zeroOutput.start [(), ()] := by
  constructor
  · rintro (_ | ⟨a, _ | ⟨b, u⟩⟩) h
    · rw [output_nil, output_nil]
    · simp only [runOut_cons, output_nil]
      rfl
    · simp only [List.length_cons] at h
      omega
  · simp only [runOut_cons, output_nil]
    change [false, true] ≠ [false, false]
    decide

private def toggle : MealyMachine Bool ℕ ℕ where
  start := false
  step q x := (!q, if q then x + 1 else x)

private def stuck : MealyMachine Bool ℕ ℕ where
  start := false
  step q x := (true, if q then x + 1 else x)

private def words : Finset (List ℕ) := {[], [3]}

-- At n = m = 2, dropping the nonempty suffix leaves only tests of length at most two.
-- Those tests miss the wrong successor at `true`. The test [3] ++ [5] ++ [3] detects it.
example : (∀ u : List ℕ, u.length ≤ 2 →
    stuck.runOut stuck.start u = toggle.runOut toggle.start u) ∧
    stuck.runOut stuck.start [3, 5, 3] = [3, 6, 4] ∧
    toggle.runOut toggle.start [3, 5, 3] = [3, 6, 3] := by
  constructor
  · rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩) h
    · rw [output_nil, output_nil]
    · simp only [runOut_cons, output_nil]
      rfl
    · simp only [runOut_cons, output_nil]
      rfl
    · simp only [List.length_cons] at h
      omega
  · constructor <;> simp only [runOut_cons, output_nil] <;> rfl

private theorem toggle_cover : [] ∈ words ∧
    ∀ q, ∃ p ∈ words, toggle.runState toggle.start p = q := by
  refine ⟨by simp [words], ?_⟩
  intro q
  cases q
  · exact ⟨[], by simp [words], state_nil _ _⟩
  · refine ⟨[3], by simp [words], ?_⟩
    rw [runState_cons, state_nil]
    rfl

private theorem toggle_separates {q r : Bool}
    (h : toggle.runOut q [3] = toggle.runOut r [3]) : q = r := by
  rw [runOut_cons, runOut_cons, output_nil, output_nil] at h
  cases q <;> cases r
  · rfl
  · change [3] = [4] at h
    cases h
  · change [4] = [3] at h
    cases h
  · rfl

private def renamed : MealyMachine (Fin 2) ℕ ℕ where
  start := 1
  step q x := if q = 1 then (0, x) else (1, x + 1)

private def encode : Bool → Fin 2
  | false => 1
  | true => 0

private theorem renamed_output (q : Bool) (u : List ℕ) :
    renamed.runOut (encode q) u = toggle.runOut q u := by
  induction u generalizing q with
  | nil => rw [output_nil, output_nil]
  | cons x u ih =>
    rw [runOut_cons, runOut_cons]
    cases q
    · change x :: renamed.runOut (encode true) u = x :: toggle.runOut true u
      rw [ih]
    · change (x + 1) :: renamed.runOut (encode false) u = (x + 1) :: toggle.runOut false u
      rw [ih]

-- Apply the theorem at m = n, with different state carriers and both alphabets infinite.
example : renamed.Conforms toggle := by
  refine toggle.conforms_of_passes_w_method words words (m := 2) (by decide)
    (fun _ _ h => toggle_separates (h [3])) toggle_cover
    ⟨by simp [words], fun q r h w => ?_⟩ renamed
    ((renamed.inFaultDomain_iff_card_le 2).mpr (by decide)) (fun p _ u _ w _ => ?_)
  · rw [toggle_separates (h [3] (by simp [words]))]
  · exact renamed_output false (p ++ u ++ w)

private def stationary : MealyMachine Bool Unit Bool where
  start := false
  step q _ := (q, false)

-- No input word reaches `true`, but the fault domain still counts that state.
example : (∀ u, stationary.runState stationary.start u = stationary.start) ∧
    ¬ stationary.InFaultDomain 1 ∧ stationary.InFaultDomain 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    induction u with
    | nil => exact state_nil _ _
    | cons a u ih =>
      rw [runState_cons]
      exact ih
  · rw [stationary.inFaultDomain_iff_card_le]
    decide
  · exact (stationary.inFaultDomain_iff_card_le 2).mpr (by decide)

private def noInput : MealyMachine Unit Empty Empty where
  start := ()
  step _ a := nomatch a

example (u : List Empty) : noInput.runOut noInput.start u = [] := by
  cases u with
  | nil => exact output_nil _ _
  | cons a _ => nomatch a

-- The empty alphabet needs neither an input letter nor an output letter. Here an existing
-- characterization-set theorem supplies W, and every possible input word is empty.
example : noInput.Conforms noInput := by
  obtain ⟨W, hnil, _, hW⟩ := noInput.exists_characterization_set
  refine noInput.conforms_of_passes_w_method {[]} W (m := 1) (by decide)
    (fun q r _ => Subsingleton.elim q r) ⟨by simp, ?_⟩ ⟨hnil, hW⟩ noInput
    ((noInput.inFaultDomain_iff_card_le 1).mpr (by decide)) (fun _ _ _ _ _ _ => rfl)
  rintro ⟨⟩
  exact ⟨[], by simp, state_nil _ _⟩

end CSLibExtTest.Logics.Testing.MealyWMethod
