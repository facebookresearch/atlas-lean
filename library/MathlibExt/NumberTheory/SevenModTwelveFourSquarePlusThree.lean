/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Prime divisors seven modulo twelve in a quadratic sequence

## References

* F. Lemmermeyer, [*Elementary Number Theory*, Homework 5 solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/hwnt05a.pdf),
  Spring 2006, problems 6–7, pp. 2–3.
-/

namespace MetaMathlibExt
private lemma divisor_three (N : ℕ) (hN : N % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % 4 = 3 := by
  induction N using Nat.recOnMul with
  | zero => simp at hN
  | one => simp at hN
  | prime p hp => exact ⟨p,hp,dvd_refl _,hN⟩
  | mul a b ha hb =>
    rw [Nat.mul_mod] at hN
    have H : ∀ u v : Fin 4, (u.val*v.val)%4=3 → u.val=3 ∨ v.val=3 := by decide
    rcases H ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩ hN with h|h
    · obtain ⟨p,hp,hd,hm⟩ := ha h; exact ⟨p,hp,hd.trans (dvd_mul_right ..),hm⟩
    · obtain ⟨p,hp,hd,hm⟩ := hb h; exact ⟨p,hp,hd.trans (dvd_mul_left ..),hm⟩

private lemma mod_three_zero (a : ZMod 3) : 4*a^2+3=0 → a=0 :=
  (show ∀ b : ZMod 3, 4*b^2+3=0 → b=0 by decide) a

private lemma class_one {m : ℤ} (hm : ¬ (3 : ℤ) ∣ m) {p : ℕ} (hp : p.Prime)
    (hd : (p : ℤ) ∣ 4 * m ^ 2 + 3) : p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd; push_cast at hz
  have hp2 : p≠2 := by rintro rfl; omega
  have hp3 : p≠3 := by
    rintro rfl; apply hm; apply (ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mp
    exact mod_three_zero m hz
  have h2 : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0; rw [Ne,ZMod.natCast_eq_zero_iff]; intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  let t := ((2:ZMod p)*m-1)/2
  have hroot : t^2+t+1=0 := by dsimp [t]; field_simp; linear_combination hz
  have ht : t^3=1 := by linear_combination (t-1)*hroot
  have hne : t≠1 := by
    intro h; rw [h] at hroot
    have hpdiv : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by convert hroot using 1; ring)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpdiv)
  have ht0 : t≠0 := by intro h; simp [h] at ht
  have ho : orderOf t=3 := ((Nat.dvd_prime Nat.prime_three).mp
    (orderOf_dvd_of_pow_eq_one ht)).resolve_left (fun h ↦ hne (orderOf_eq_one_iff.mp h))
  have hd' := ZMod.orderOf_dvd_card_sub_one ht0; rw [ho] at hd'; have := hp.two_le; omega

private lemma exists_seven {m : ℤ} (hm : ¬ (3 : ℤ) ∣ m) :
    ∃ p : ℕ, p.Prime ∧ p % 12 = 7 ∧ (p : ℤ) ∣ 4 * m ^ 2 + 3 := by
  let N := (4*m^2+3).toNat
  have hn : (N:ℤ)=4*m^2+3 := Int.toNat_of_nonneg (by positivity)
  have hm4 : N%4=3 := by omega
  obtain ⟨p,hp,hd,hp4⟩ := divisor_three N hm4
  have hd' : (p:ℤ) ∣ 4*m^2+3 := hn ▸ (by exact_mod_cast hd : (p:ℤ) ∣ (N:ℤ))
  have := class_one hm hp hd'; exact ⟨p,hp,by omega,hd'⟩

/-- **A fresh prime seven modulo twelve divides four times a square plus three.**
For every integer $m$ not divisible by three, all prime divisors of $4m^2+3$ are one modulo
three, and at least one is seven modulo twelve. If $m$ is the product of a finite list of
primes seven modulo twelve (empty product one), such a prime divisor is absent from the list.

Source: F. Lemmermeyer, [*Elementary Number Theory*, Homework 5 solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/hwnt05a.pdf),
problems 6–7, pp. 2–3, prove the divisor condition and use the product to find a new prime.
The empty-list case is included here. -/
public theorem seven_mod_twelve_divisor_four_square_plus_three :
    (∀ m : ℤ, ¬ (3 : ℤ) ∣ m →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ 4 * m ^ 2 + 3 → p % 3 = 1) ∧
        ∃ p : ℕ, p.Prime ∧ p % 12 = 7 ∧ (p : ℤ) ∣ 4 * m ^ 2 + 3) ∧
      ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p ∧ p % 12 = 7) →
        ∃ p : ℕ, p.Prime ∧ p % 12 = 7 ∧ p ∣ 4 * l.prod ^ 2 + 3 ∧ p ∉ l := by
  refine ⟨fun _ hm ↦ ⟨fun _ hp hd ↦ class_one hm hp hd,exists_seven hm⟩,?_⟩
  intro l hl
  have mod3 (s : List ℕ) (hs : ∀ p ∈ s, p%12=7) : s.prod%3=1 := by
    induction s with
    | nil => decide
    | cons a as ih =>
      have ha := hs a (by simp)
      rw [List.prod_cons,Nat.mul_mod,ih (fun p h ↦ hs p (by simp [h])),show a%3=1 by omega]
  have H := mod3 l (fun p h ↦ (hl p h).2)
  obtain ⟨p,hp,h7,hd⟩ := exists_seven (m := l.prod) (by exact_mod_cast (by omega : ¬3 ∣ l.prod))
  have hdn : p ∣ 4*l.prod^2+3 := by exact_mod_cast hd
  refine ⟨p,hp,h7,hdn,?_⟩; intro hin
  have hdL := List.dvd_prod hin
  have hd3 : p ∣ 3 := (Nat.dvd_add_right (hdL.mul_left (4*l.prod))).mp (by
    simpa only [sq,mul_assoc] using hdn)
  have := Nat.le_of_dvd (by decide : 0<3) hd3; omega

end MetaMathlibExt
