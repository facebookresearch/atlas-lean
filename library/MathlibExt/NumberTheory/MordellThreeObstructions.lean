/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three integral Mordell equations without solutions

In each case a factor of a sum of two squares is positive and congruent to three modulo four.
One of the squares is a power of two, so no prime congruent to three modulo four can divide
this sum.

## References

* K. Conrad, [*Examples of Mordell’s equation*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mordelleqn1.pdf),
  §2, Theorems 2.1–2.3, pp. 1–2.
-/

namespace MetaMathlibExt

private lemma prime_three (n : ℕ) (h : (n : ZMod 4) = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod 4) = 3 := by
  induction n using Nat.recOnMul with
  | zero => exact False.elim ((by decide : ((0:ℕ):ZMod 4) ≠ 3) h)
  | one => exact False.elim ((by decide : ((1:ℕ):ZMod 4) ≠ 3) h)
  | prime p hp => exact ⟨p,hp,dvd_refl _,h⟩
  | mul a b iha ihb =>
    rw [Nat.cast_mul] at h
    have H : ∀ x y : ZMod 4, x * y = 3 → x = 3 ∨ y = 3 := by decide
    rcases H _ _ h with ha | hb
    · obtain ⟨p,hp,hd,he⟩ := iha ha
      exact ⟨p,hp,dvd_mul_of_dvd_left hd _,he⟩
    · obtain ⟨p,hp,hd,he⟩ := ihb hb
      exact ⟨p,hp,dvd_mul_of_dvd_right hd _,he⟩

private lemma obstruction {N y : ℤ} (a : ℕ) (hN : 0 ≤ N) (h : (N : ZMod 4) = 3)
    (hd : N ∣ y ^ 2 + ((2 : ℤ) ^ a) ^ 2) : False := by
  lift N to ℕ using hN
  obtain ⟨p,hp,hpN,hp4⟩ := prime_three N (by exact_mod_cast h)
  have h₄ : p % 4 = 3 := by
    simpa only [ZMod.val_natCast, show (3 : ZMod 4).val = 3 by decide]
      using congrArg ZMod.val hp4
  let _ : Fact p.Prime := ⟨hp⟩
  have hpm : (p:ℤ) ∣ y ^ 2 + ((2 : ℤ) ^ a) ^ 2 := (Int.natCast_dvd_natCast.mpr hpN).trans hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpm
  push_cast at hz
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro e
    have he : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide : 0<2) he; omega
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (pow_ne_zero a h₂)
    (eq_neg_of_add_eq_zero_left hz)) h₄

private lemma residue {x y : ℤ} (h : (y : ZMod 4) ^ 2 = (x : ZMod 4) ^ 3 + 3) : (x : ZMod 4) = 1 :=
  (show ∀ x y : ZMod 4, y ^ 2=x ^ 3 + 3 → x=1 by decide) _ _ h

/-- **No integral points for constant seven.** For integers $x,y$, $y ^ 2\ne x ^ 3 + 7$.

Source: K. Conrad, [*Examples of Mordell’s equation*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mordelleqn1.pdf),
§2, Theorem 2.1, pp. 1–2. -/
public theorem mordell_add_seven_ne (x y : ℤ) : y ^ 2 ≠ x ^ 3 + 7 := by
  intro e
  have h := congrArg (Int.castRingHom (ZMod 4)) e
  have hx := residue (x := x) (y := y) (by
    simpa only [map_pow, map_add, map_ofNat, Int.coe_castRingHom,
      show (7 : ZMod 4) = 3 by decide] using h)
  apply obstruction (N := x ^ 2 - 2 * x + 4) (y := y) 0 (by nlinarith [sq_nonneg (x - 1)])
  · push_cast; rw [hx]; decide
  · use x + 2; rw [e]; ring

/-- **No integral points for constant minus five.** For integers $x,y$, $y ^ 2\ne x ^ 3 - 5$.

Source: K. Conrad, [*Examples of Mordell’s equation*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mordelleqn1.pdf),
§2, Theorem 2.2, p. 2. -/
public theorem mordell_sub_five_ne (x y : ℤ) : y ^ 2 ≠ x ^ 3 - 5 := by
  intro e
  have h := congrArg (Int.castRingHom (ZMod 4)) e
  have hx := residue (x := x) (y := y) (by
    simpa only [map_pow, map_sub, map_add, map_neg, map_ofNat, Int.coe_castRingHom,
      Int.cast_add, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, sub_eq_add_neg,
      show -(5 : ZMod 4) = 3 by decide] using h)
  apply obstruction (N := x ^ 2 + x + 1) (y := y) 1 (by nlinarith [sq_nonneg (2 * x + 1)])
  · push_cast; rw [hx]; decide
  · use x - 1; rw [e]; ring

/-- **No integral points for constant eleven.** For integers $x,y$, $y ^ 2\ne x ^ 3 + 11$.

Source: K. Conrad, [*Examples of Mordell’s equation*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mordelleqn1.pdf),
§2, Theorem 2.3, p. 2. -/
public theorem mordell_add_eleven_ne (x y : ℤ) : y ^ 2 ≠ x ^ 3 + 11 := by
  intro e
  have h := congrArg (Int.castRingHom (ZMod 4)) e
  have hx := residue (x := x) (y := y) (by
    simpa only [map_pow, map_add, map_ofNat, Int.coe_castRingHom,
      show (11 : ZMod 4) = 3 by decide] using h)
  apply obstruction (N := x ^ 2 - 3 * x + 9) (y := y) 2 (by nlinarith [sq_nonneg (2 * x - 3)])
  · push_cast; rw [hx]; decide
  · use x + 3; rw [e]; ring

end MetaMathlibExt
