/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrenceCardAbsLeDominantRootPowLeSqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A recurrence with roots 2 and 3 and a zero initial term -/

namespace MathlibExtTest.NumberTheory.Recurrences
namespace EulerFunctionLinearRecurrenceCardAbsLeDominantRootPowLeSqrt

open Polynomial

private def recurrence : LinearRecurrence ℤ := ⟨2, ![-6, 5]⟩

private def terms (n : ℕ) : ℤ := 2 * 3 ^ n - 3 * 2 ^ n

private theorem solution : recurrence.IsSolution (fun n => terms (n + 1)) := by
  intro n
  change terms (n + 2 + 1) = ∑ i : Fin 2, recurrence.coeffs i * terms (n + i + 1)
  simp [recurrence, Fin.sum_univ_two, terms, pow_succ]
  ring

private theorem minimal (E : LinearRecurrence ℤ)
    (hE : E.IsSolution (fun n => terms (n + 1))) : recurrence.order ≤ E.order := by
  obtain ⟨k, a⟩ := E
  change 2 ≤ k
  by_contra! h
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · have hh := hE 1
    change terms 2 = ∑ j : Fin 0, a j * terms (1 + j + 1) at hh
    norm_num [terms] at hh
  · have hh := hE 0
    change terms 2 = ∑ j : Fin 1, a j * terms (0 + j + 1) at hh
    norm_num [terms, Fin.sum_univ_one] at hh

private theorem charPoly_complex :
    (recurrence.charPoly.map (Int.castRingHom ℂ)) = (X - C 2) * (X - C 3) := by
  change (monomial 2 1 - ∑ j : Fin 2, monomial j.val (![-6, 5] j)).map (Int.castRingHom ℂ) = _
  rw [Fin.sum_univ_two]
  norm_num [← C_mul_X_pow_eq_monomial, C_ofNat]
  ring

private theorem roots (z : ℂ) :
    (recurrence.charPoly.map (Int.castRingHom ℂ)).IsRoot z ↔ z = 2 ∨ z = 3 := by
  rw [charPoly_complex, IsRoot.def, eval_mul, mul_eq_zero]
  simp [sub_eq_zero]

private theorem nondegenerate (a b : ℂ)
    (ha : (recurrence.charPoly.map (Int.castRingHom ℂ)).IsRoot a)
    (hb : (recurrence.charPoly.map (Int.castRingHom ℂ)).IsRoot b) :
    a ≠ 0 ∧ (a ≠ b → ∀ m : ℕ, 0 < m → (a / b) ^ m ≠ 1) := by
  have hna : a ≠ 0 := by rcases (roots a).mp ha with rfl | rfl <;> norm_num
  refine ⟨hna, fun h m hm hpow => ?_⟩
  have hnorm := congrArg norm hpow
  rw [norm_pow, norm_div, norm_one] at hnorm
  rcases (roots a).mp ha with rfl | rfl <;> rcases (roots b).mp hb with rfl | rfl
  · exact h rfl
  · have hm' : (2 / 3 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hm.ne'
    exact hm'.ne (by simpa using hnorm)
  · have hm' : 1 < (3 / 2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) hm.ne'
    exact hm'.ne' (by simpa using hnorm)
  · exact h rfl

example :
    ∃ c : ℝ, 0 < c ∧ c < 1 / 3 ∧ ∃ x₀ C : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n => (|terms n| : ℝ) ≤ (3 : ℝ) ^ ((n : ℝ) * (1 - x ^ (-c))))).card
        ≤ C * Real.sqrt x := by
  have hroots : ∃ a b : ℂ,
      (recurrence.charPoly.map (Int.castRingHom ℂ)).IsRoot a ∧
      (recurrence.charPoly.map (Int.castRingHom ℂ)).IsRoot b ∧ a ≠ b :=
    ⟨2, 3, (roots 2).mpr (Or.inl rfl), (roots 3).mpr (Or.inr rfl), by norm_num⟩
  have hmax (b : ℂ) (hb : (recurrence.charPoly.map (Int.castRingHom ℂ)).IsRoot b) :
      ‖b‖ ≤ ‖(3 : ℂ)‖ := by
    rcases (roots b).mp hb with rfl | rfl <;> norm_num
  simpa using MetaMathlibExt.card_abs_le_dominant_root_pow_le_sqrt recurrence terms
    solution minimal nondegenerate hroots 3 ((roots 3).mpr (Or.inr rfl)) hmax

end EulerFunctionLinearRecurrenceCardAbsLeDominantRootPowLeSqrt
end MathlibExtTest.NumberTheory.Recurrences
