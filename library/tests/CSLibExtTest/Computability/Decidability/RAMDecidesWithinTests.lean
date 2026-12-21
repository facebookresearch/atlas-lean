/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.RAMMachines

@[expose] public section

/-!
# Tests for deciding predicates on words with a RAM within a time bound

* `isEmptyProg` reads the length of the input from register `0` and decides whether the word is
  empty within four steps, whatever the coding of the letters.
* The empty program halts at once with `0` in the accumulator, so it decides the empty predicate
  within no step, but decides no predicate that holds of some word.
-/

set_option autoImplicit false

open Cslib.Decidability

namespace CSLibExtTest.Computability.Decidability.RAMDecidesWithin

/-- Load the length of the input; if it is `0`, jump to `load 1`, which ends the program;
otherwise load `0` and halt. -/
def isEmptyProg : List RAMInstr :=
  [.load (.dir 0), .jz 4, .load (.imm 0), .halt, .load (.imm 1)]

/-- On the empty word the program halts after three steps with `1` in the accumulator. -/
theorem isEmptyProg_nil (e : Bool → ℕ) :
    ramExecN isEmptyProg 3 (ramInit (([] : List Bool).length :: ([] : List Bool).map e)) =
      ⟨5, 1, fun i ↦ ([0] : List ℕ).getD i 0⟩ := rfl

/-- On a nonempty word the program halts after four steps with `0` in the accumulator. -/
theorem isEmptyProg_cons (e : Bool → ℕ) (a : Bool) (w : List Bool) :
    (ramExecN isEmptyProg 4 (ramInit ((a :: w).length :: (a :: w).map e))).pc = 5 ∧
      (ramExecN isEmptyProg 4 (ramInit ((a :: w).length :: (a :: w).map e))).acc = 0 :=
  ⟨rfl, rfl⟩

/-- The program decides whether the input word is empty within four steps, for every coding of
the letters. -/
example (e : Bool → ℕ) : RAMDecidesWithin e isEmptyProg (fun w ↦ w = []) (fun _ ↦ 4) := by
  intro w
  cases w with
  | nil =>
    refine ⟨3, by decide, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · rw [isEmptyProg_nil]
      decide
    · rw [isEmptyProg_nil]
  | cons a w =>
    obtain ⟨hpc, hacc⟩ := isEmptyProg_cons e a w
    exact ⟨4, le_rfl, by rw [hpc]; decide, Or.inr ⟨List.cons_ne_nil a w, hacc⟩⟩

/-- The empty program decides the predicate that holds of no word, within no step. -/
example (e : Bool → ℕ) : RAMDecidesWithin e [] (fun _ ↦ False) (fun _ ↦ 0) :=
  fun _ ↦ ⟨0, le_rfl, Nat.zero_le _, Or.inr ⟨not_false, rfl⟩⟩

/-- The empty program does not decide emptiness, whatever the time bound: it halts at once with
`0` in the accumulator, also on the empty word. -/
example (e : Bool → ℕ) (B : List Bool → ℕ) :
    ¬ RAMDecidesWithin e [] (fun w ↦ w = []) B := by
  intro h
  obtain ⟨t, -, -, hout⟩ := h []
  have hstay : ramExecN [] t (ramInit (([] : List Bool).length :: ([] : List Bool).map e)) =
      ramInit (([] : List Bool).length :: ([] : List Bool).map e) :=
    ramExecN_eq_of_halted (t₁ := 0) (Nat.zero_le _) (Nat.zero_le t)
  rw [hstay] at hout
  rcases hout with ⟨-, hacc⟩ | ⟨hne, -⟩
  · simp [ramInit] at hacc
  · exact hne rfl

end CSLibExtTest.Computability.Decidability.RAMDecidesWithin
