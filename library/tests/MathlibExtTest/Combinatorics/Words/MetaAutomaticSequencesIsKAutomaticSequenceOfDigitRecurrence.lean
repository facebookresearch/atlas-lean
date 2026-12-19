/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesIsKAutomaticSequenceOfDigitRecurrence
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Words.ThueMorseQuartoFactors

/-!
# Tests of the digit recurrence criterion

Concrete instances use both sides of a neighborhood, both nonzero lower-depth
inputs, and an initial value for which the recurrence fails.
-/

namespace MathlibExtTest.Combinatorics.Words
namespace MetaAutomaticSequencesIsKAutomaticSequenceOfDigitRecurrence

open MetaMathlibExt

private def neighborRule (j : ℕ)
    (v : Fin 3 ⊕ {p : ℕ × ℕ // p.1 ≤ 0 ∧ p.2 < 2 ^ p.1 ∧ p ≠ (0, 0)} → ZMod 3) :
    ZMod 3 := v (Sum.inl 0) + v (Sum.inl 2) + j

example : IsKAutomaticSequence 2 (fun n : ℕ => (n : ZMod 3)) := by
  apply isKAutomaticSequence_of_digit_recurrence _ 2 (by decide) 0 1 1 1 neighborRule
  intro n hn j _
  have hn' : 1 ≤ n := hn
  simp [neighborRule, Nat.cast_sub hn']
  ring

private def lowerRule (j : ℕ)
    (v : Fin 1 ⊕ {p : ℕ × ℕ // p.1 ≤ 1 ∧ p.2 < 2 ^ p.1 ∧ p ≠ (0, 0)} → Bool) :
    Bool :=
  let x := if j < 2 then v (Sum.inr ⟨(1, 0), by decide⟩)
    else v (Sum.inr ⟨(1, 1), by decide⟩)
  if j % 2 = 0 then x else !x

example : IsKAutomaticSequence 2 thueMorse := by
  apply isKAutomaticSequence_of_digit_recurrence _ 2 (by decide) 1 0 0 0 lowerRule
  intro n _ j hj
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by norm_num at hj; omega
  rcases hj' with rfl | rfl | rfl | rfl
  · simpa [lowerRule, ← Nat.mul_assoc] using thueMorse_double (2 * n)
  · simpa [lowerRule, ← Nat.mul_assoc] using thueMorse_double_add_one (2 * n)
  · have h : 4 * n + 2 = 2 * (2 * n + 1) := by omega
    simpa [lowerRule, h] using thueMorse_double (2 * n + 1)
  · have h : 4 * n + 3 = 2 * (2 * n + 1) + 1 := by omega
    simpa [lowerRule, h] using thueMorse_double_add_one (2 * n + 1)

private def changedInitial (n : ℕ) : Bool := if n = 0 then true else thueMorse n

private def eventualRule (j : ℕ)
    (v : Fin 1 ⊕ {p : ℕ × ℕ // p.1 ≤ 0 ∧ p.2 < 2 ^ p.1 ∧ p ≠ (0, 0)} → Bool) :
    Bool := if j = 0 then v (Sum.inl 0) else !v (Sum.inl 0)

example : IsKAutomaticSequence 2 changedInitial := by
  apply isKAutomaticSequence_of_digit_recurrence _ 2 (by decide) 0 0 0 1 eventualRule
  intro n hn j hj
  have hn0 : n ≠ 0 := by omega
  have hj' : j = 0 ∨ j = 1 := by norm_num at hj; omega
  rcases hj' with rfl | rfl
  · have h2 : 2 * n ≠ 0 := by omega
    simp [eventualRule, changedInitial, hn0, h2, thueMorse_double]
  · simp [eventualRule, changedInitial, hn0, thueMorse_double_add_one]

example : changedInitial 1 ≠ changedInitial 3 := by decide

example : changedInitial 1 ≠ eventualRule 1
    (Sum.elim (fun _ : Fin 1 => changedInitial 0)
      (fun p => changedInitial (2 ^ p.1.1 * 0 + p.1.2))) := by decide

end MetaAutomaticSequencesIsKAutomaticSequenceOfDigitRecurrence
end MathlibExtTest.Combinatorics.Words
