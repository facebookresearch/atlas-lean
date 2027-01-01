/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceDivisibility
import Mathlib.Tactic.Ring

/-!
# Irregular second-order recurrences modulo two

Let `a, b` be integers and let the integer sequence `w` satisfy
`w (n + 2) = a * w (n + 1) + b * w n` for every natural `n`, and put `D = a ^ 2 + 4 * b`.

Suppose that `b` is odd and that `w 0` and `w 1` are not both even. If `w` is `2`-irregular, then
all its terms are odd, by the all-or-none divisibility theorem; without the second assumption the
zero sequence is a counterexample. The recurrence at zero then forces `a` to be even. Conversely, if
`a` is even and `b`, `w 0`, `w 1` are odd, the initial determinant vanishes in `ZMod 2`.
-/

namespace MetaMathlibExt

private theorem cast_zmod_two_eq_one {z : ℤ} (hz : ¬ (2 : ℤ) ∣ z) : (z : ZMod 2) = 1 := by
  have hnz : (z : ZMod 2) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hz
  have hlo := ZMod.val_pos.mpr hnz
  have hhi := ZMod.val_lt (z : ZMod 2)
  apply ZMod.val_injective 2
  rw [ZMod.val_one'' (by decide : (2 : ℕ) ≠ 1)]
  omega

/-- **Lemma 2.2 (v).** Let `a, b` be integers, let the integer sequence `w` satisfy
`w (n + 2) = a * w (n + 1) + b * w n` for every natural `n`, and put `D = a ^ 2 + 4 * b`. If `b` is
odd and `w₀, w₁` are not both even, then `w` is `2`-irregular iff `a` is even, `b` is odd and
`w₀, w₁` are odd; in that case `2 ∣ D` and every `w_n` is odd.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Lemma 2.2 (v) (`integers-2025-A1-lem-2-2`). -/
public theorem not_isRegularMod_two_iff
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) (hb : ¬ (2 : ℤ) ∣ b)
        (hw01 : ¬ ((2 : ℤ) ∣ w 0 ∧ (2 : ℤ) ∣ w 1)) :
    (¬ IsRegularMod w 2 ↔ (2 : ℤ) ∣ a ∧ ¬ (2 : ℤ) ∣ b ∧ ¬ (2 : ℤ) ∣ w 0 ∧ ¬ (2 : ℤ) ∣ w 1) ∧
      (¬ IsRegularMod w 2 → (2 : ℤ) ∣ a ^ 2 + 4 * b ∧ ∀ n : ℕ, ¬ (2 : ℤ) ∣ w n) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have step :
      (w 2 : ZMod 2) = (a : ZMod 2) * (w 1 : ZMod 2) + (b : ZMod 2) * (w 0 : ZMod 2) := by
    simpa only [Int.cast_add, Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod 2)) (hw 0)
  have odd_terms (hirr : ¬ IsRegularMod w 2) : ∀ n : ℕ, ¬ (2 : ℤ) ∣ w n := by
    rcases dvd_all_or_not_dvd_all_of_not_isRegularMod hw hb hirr with hall | hnone
    · exact (hw01 ⟨hall 0, hall 1⟩).elim
    · exact hnone
  have even_coefficient (hirr : ¬ IsRegularMod w 2) : (2 : ℤ) ∣ a := by
    have h := odd_terms hirr
    have hs := step
    simp only [cast_zmod_two_eq_one (h 2), cast_zmod_two_eq_one (h 1),
      cast_zmod_two_eq_one hb, cast_zmod_two_eq_one (h 0), mul_one] at hs
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp
      (add_right_cancel (hs.symm.trans (zero_add (1 : ZMod 2)).symm))
  refine ⟨⟨fun hirr => ⟨even_coefficient hirr, hb, odd_terms hirr 0, odd_terms hirr 1⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, _, hw0, hw1⟩
    have ha0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr ha
    have hw2 : (w 2 : ZMod 2) = 1 := by
      simpa only [ha0, cast_zmod_two_eq_one hw0, cast_zmod_two_eq_one hw1,
        cast_zmod_two_eq_one hb, zero_mul, mul_one, zero_add] using step
    apply not_isRegularMod_iff_cast_det_eq_zero.mpr
    simp only [cast_zmod_two_eq_one hw0, cast_zmod_two_eq_one hw1, hw2, one_mul, one_pow, sub_self]
  · intro hirr
    refine ⟨?_, odd_terms hirr⟩
    obtain ⟨a', ha'⟩ := even_coefficient hirr
    refine ⟨2 * a' ^ 2 + 2 * b, ?_⟩
    rw [ha']
    ring

end MetaMathlibExt
