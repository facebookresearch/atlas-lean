/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Set.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisor parametrization of two-term Egyptian fractions

Clearing denominators in $a/b=1/x+1/y$ gives $(ax-b)(ay-b)=b^2$. The condition $x<y$
selects the factor below $b$ and removes the symmetry in the pair. In lowest terms one
congruence suffices for both denominators to be integral.

## References

* D. Eppstein, *Algorithms for Egyptian Fractions*,
  [Brute Force](https://ics.uci.edu/~eppstein/numth/egypt/force.html),
  reduction to divisors in the two-term case preceding the enumeration example.
-/

namespace MathlibExt.NumberTheory

private lemma cleared {a b x y : ℕ} (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    (a : ℚ) / b = 1 / x + 1 / y ↔ a * x * y = b * x + b * y := by
  have B : (b : ℚ) ≠ 0 := by positivity
  have X : (x : ℚ) ≠ 0 := by positivity
  have Y : (y : ℚ) ≠ 0 := by positivity
  constructor
  · intro h; field_simp at h; exact_mod_cast (by linarith : (a : ℚ) * x * y = b * x + b * y)
  · intro h; field_simp; exact_mod_cast (by linarith : a * x * y = b * (y + x))

private lemma factors {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hxy : x < y)
    (he : (a : ℚ) / b = 1 / x + 1 / y) :
    0 < a * x - b ∧ a * x - b < b ∧ a * x - b + b = a * x ∧ a * y - b + b = a * y ∧
      (a * x - b) * (a * y - b) = b ^ 2 := by
  have hh := (cleared hb hx (hx.trans hxy)).mp he
  have bx : b < a * x := by
    by_contra! h; nlinarith [Nat.mul_le_mul_right y h, Nat.mul_pos hb hx]
  have by' : b < a * y := bx.trans (Nat.mul_lt_mul_of_pos_left hxy ha)
  have xx := Nat.sub_add_cancel bx.le
  have yy := Nat.sub_add_cancel by'.le
  have hmul : (a * x - b) * (a * y - b) = b ^ 2 := by
    have H : a * x * (a * y) = a * (b * x + b * y) := by rw [← hh]; ring
    nth_rw 1 [← xx, ← yy] at H
    nlinarith [congrArg (fun t : ℕ ↦ b * t) xx, congrArg (fun t : ℕ ↦ b * t) yy]
  refine ⟨by omega, ?_, xx, yy, hmul⟩
  have hlt : a * x - b < a * y - b := by have := Nat.mul_lt_mul_of_pos_left hxy ha; omega
  by_contra! H
  have := Nat.mul_lt_mul_of_pos_left (H.trans_lt hlt) hb
  nlinarith [Nat.mul_le_mul_right (a * y - b) H]

/-- **Two-term Egyptian expansions via divisors.** Let $a,b$ be coprime positive integers.
The map $(x,y)\mapsto ax-b$ is a bijection from the positive solutions with $x<y$ of
$a/b=1/x+1/y$ to the positive divisors $d<b$ of $b^2$ for which $a\mid b+d$.

Source: D. Eppstein, *Algorithms for Egyptian Fractions*, Brute Force, discussion of the
$k=2$ factorization and its integrality test,
<https://ics.uci.edu/~eppstein/numth/egypt/force.html>.
-/
public theorem bijOn_two_unit_denominators (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) : Set.BijOn (fun z : ℕ × ℕ ↦ a * z.1 - b)
      {z | 0 < z.1 ∧ z.1 < z.2 ∧ (a : ℚ) / b = 1 / z.1 + 1 / z.2}
      {d | 0 < d ∧ d < b ∧ d ∣ b ^ 2 ∧ a ∣ b + d} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hxy, he⟩
    obtain ⟨hpos, hlt, hx', _, hprod⟩ := factors (x := x) (y := y) ha hb hx hxy he
    exact ⟨hpos, hlt, ⟨_, hprod.symm⟩, ⟨x, by change b + (a * x - b) = a * x; omega⟩⟩
  · rintro ⟨x, y⟩ ⟨hx, hxy, he⟩ ⟨u, v⟩ ⟨hu, huv, he'⟩ h
    change a * x - b = a * u - b at h
    obtain ⟨hpos, _, hx', hy', hp⟩ := factors (x := x) (y := y) ha hb hx hxy he
    obtain ⟨_, _, hu', hv', hq⟩ := factors (x := u) (y := v) ha hb hu huv he'
    have hxu : x = u := Nat.eq_of_mul_eq_mul_left ha (by omega)
    subst u
    have hsame := Nat.eq_of_mul_eq_mul_left hpos (hp.trans hq.symm)
    have hyv : y = v := Nat.eq_of_mul_eq_mul_left ha (by omega)
    exact Prod.ext rfl hyv
  · rintro d ⟨hd, hdb, hdiv, hx⟩
    obtain ⟨e, he⟩ := hdiv
    obtain ⟨x, hx⟩ := hx
    have hcop : a.Coprime d := (hab.pow_right 2).of_dvd_right ⟨e, he⟩
    have hy : a ∣ b + e := by
      apply hcop.dvd_of_dvd_mul_left
      exact ⟨b * x, by nlinarith [congrArg (fun t : ℕ ↦ b * t) hx]⟩
    obtain ⟨y, hy⟩ := hy
    have hde : d < e := by
      by_contra! H
      nlinarith [Nat.mul_le_mul_left d H, Nat.mul_lt_mul_of_pos_left hdb hd,
        Nat.mul_lt_mul_of_pos_right hdb hb]
    have hxp : 0 < x := by by_contra! H; simp [Nat.eq_zero_of_le_zero H] at hx; omega
    have hxy : x < y := by by_contra! H; have := Nat.mul_le_mul_left a H; omega
    refine ⟨⟨x, y⟩, ⟨hxp, hxy, (cleared hb hxp (hxp.trans hxy)).mpr ?_⟩, ?_⟩
    · apply Nat.eq_of_mul_eq_mul_left ha
      have H := congrArg₂ (· * ·) hx hy
      nlinarith [congrArg (fun t : ℕ ↦ b * t) hx, congrArg (fun t : ℕ ↦ b * t) hy]
    · change a * x - b=d; omega

end MathlibExt.NumberTheory
