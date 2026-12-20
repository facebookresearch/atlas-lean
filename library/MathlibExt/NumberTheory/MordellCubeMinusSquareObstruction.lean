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

/-!
# An obstruction to integral points on a family of Mordell curves

## References

* F. Lemmermeyer, [*Elementary Number Theory*, Homework 4 solutions](http://www.fen.bilkent.edu.tr/~franz/nt/nthw04a.pdf),
  Spring 2005, problem 2, pp. 1–2.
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

/-- **An obstruction to integral points when the Mordell parameter is a cube minus a square.**
Let $m,n$ be integers with $m\equiv2\pmod4$ and $n$ odd. Suppose no positive prime
$p\equiv3\pmod4$ divides $n$. Then there are no integers $x,y$ satisfying
$y^2=x^3+m^3-n^2$.

Source: F. Lemmermeyer, [*Elementary Number Theory*, Homework 4 solutions](http://www.fen.bilkent.edu.tr/~franz/nt/nthw04a.pdf),
problem 2, pp. 1–2, proves nonexistence for this family under these hypotheses. -/
public theorem mordell_cube_minus_square_obstruction (m n : ℤ) (hm : m % 4 = 2) (hn : Odd n)
    (hpr : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p:ℤ) ∣ n) (x y : ℤ) :
    y ^ 2 ≠ x ^ 3 + m ^ 3 - n ^ 2 := by
  intro he; obtain ⟨k,hk⟩ := hn
  have hpos : 0 < x^2-x*m+m^2 := by
    have h : m ≠ 0 := by omega
    nlinarith [sq_nonneg (2*x-m),sq_pos_of_ne_zero h]
  have hf : y^2+n^2=(x+m)*(x^2-x*m+m^2) := by linear_combination he
  have hxm : 0 < x+m := by
    by_contra! h; have := mul_nonpos_of_nonpos_of_nonneg h hpos.le
    nlinarith [sq_nonneg y,sq_pos_of_ne_zero (by omega : n≠0)]
  have hm4 : (m:ZMod 4)=2 := by
    rw [← ZMod.intCast_mod m 4]; change ((m%4:ℤ):ZMod 4)=2; rw [hm]; decide
  have hr := congrArg (fun t : ℤ ↦ (t:ZMod 4)) he
  rw [hk] at hr; push_cast at hr; rw [hm4] at hr
  have hx4 : (x:ZMod 4)=1 := (show ∀ a b c : ZMod 4,
      b^2=a^3+2^3-(2*c+1)^2 → a=1 by decide) x y k hr
  let N := (x+m).toNat
  have hN : (N:ℤ)=x+m := Int.toNat_of_nonneg hxm.le
  have hN4 : (N:ZMod 4)=3 := by
    have H := congrArg (fun t : ℤ ↦ (t:ZMod 4)) hN; push_cast at H; rw [H,hx4,hm4]; decide
  have hNr : N%4=3 :=
    (ZMod.val_natCast ..).symm.trans ((congrArg ZMod.val hN4).trans (by decide))
  obtain ⟨p,hp,hd,h3⟩ := divisor_three N hNr; let : Fact p.Prime := ⟨hp⟩
  have hx : (p:ℤ) ∣ x+m := hN ▸ (by exact_mod_cast hd : (p:ℤ) ∣ (N:ℤ))
  have hF : (p:ℤ) ∣ y^2+n^2 := hf ▸ hx.trans (dvd_mul_right ..)
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hF; push_cast at h0
  have hn0 : (n:ZMod p)≠0 := fun h ↦ hpr p hp h3 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  apply (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp _ h3
  refine ⟨(y:ZMod p)/n,?_⟩; field_simp; linear_combination -h0

end MetaMathlibExt
