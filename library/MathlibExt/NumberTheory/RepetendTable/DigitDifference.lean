/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Differences of repetend digits

`MetaMathlibExt.repetend_digit_sub_eq` expresses the signed difference of two digits of
`1 / n` in terms of the remainders before and after their long-division steps.

If $p>3$ is prime and $i>0$, every element $a$ of multiplicative order six in
$\mathbb{Z}/p^i\mathbb{Z}$ satisfies $a-a^2=1$.

For a prime $p \equiv 1 \pmod 6$ and $i,j \in \mathbb{N}$, let $n = p^i$ and
let $B < n$ have order $6p^j$ modulo $n$. When $d,e$ are natural numbers congruent to
$2fp^j,fp^j$ modulo $6p^j$ for $f = \pm 1$, the difference of the two corresponding
base-$B$ digits, multiplied by $n$, equals the stated remainder expression and is $0$ or $n$.
The order hypothesis excludes $i=0$ and does not require $j>0$.

## References

* R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
  Article A26, pp. 1–53, Lemma 7 (p. 16), Lemma 13(a) and Lemma 14 (p. 20).
  https://math.colgate.edu/~integers/z26/z26.pdf#page=20
* The reduction of exponents modulo the order also appears in
  `repetend_column_eq_column_of_mul_modEq_one`'s argument in
  `MathlibExt.NumberTheory.RepetendTable.InverseColumns`.
-/

namespace MetaMathlibExt

set_option linter.unusedVariables false in
/-- **Differences of repetend digits.** Let $n \ge 1$ and $b$ be natural numbers (no coprimality
$\gcd(b, n) = 1$ is needed). For $x, j \ge 0$ put $b_x = b^x \bmod n$ and
$r_{x,j} = \lfloor b_x^{j+1}/n \rfloor \bmod b_x$. Then for all natural numbers $y, m, d, e$,
$$n (r_{ym,e} - r_{y,d}) = b_{ym} b_{yme} - b_{ym(e+1)} - b_y b_{yd} + b_{y(d+1)}.$$

Booth and Horton (Lemma 7) assume $\gcd(b, n) = 1$; the identity for arbitrary natural $b$ is
derived here.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 7 (`integers-2025-A26-lem-7`). -/
public theorem repetend_digit_sub_eq (n b y m d e : ℕ) (hn : 0 < n) :
    let r : ℕ → ℕ → ℕ := fun x j => (b ^ x % n) ^ (j + 1) / n % (b ^ x % n)
    (n : ℤ) * ((r (y * m) e : ℤ) - r y d) =
      ((b ^ (y * m) % n : ℕ) : ℤ) * (b ^ (y * m * e) % n : ℕ) -
        (b ^ (y * m * (e + 1)) % n : ℕ) -
        ((b ^ y % n : ℕ) : ℤ) * (b ^ (y * d) % n : ℕ) + (b ^ (y * (d + 1)) % n : ℕ) := by
  intro r
  let B (x : ℕ) := b ^ x % n
  have hpow (x j : ℕ) : B x ^ j % n = B (x * j) := by
    simp only [B, pow_mul, ← Nat.pow_mod]
  have step (x j : ℕ) :
      (n : ℤ) * r x j + B (x * (j + 1)) = (B x : ℤ) * B (x * j) := by
    have digit : r x j = B x * B (x * j) / n := by
      change B x ^ (j + 1) / n % B x = _
      rw [← Nat.mod_mul_left_div_self, pow_succ', Nat.mul_mod_mul_left, hpow]
    have rem : B x * B (x * j) % n = B (x * (j + 1)) := by
      rw [← hpow x (j + 1), ← hpow x j, pow_succ', Nat.mul_mod_mod]
    rw [digit, ← rem]
    exact_mod_cast Nat.div_add_mod (B x * B (x * j)) n
  have h₁ := step (y * m) e
  have h₂ := step y d
  dsimp only [B] at h₁ h₂
  rw [Int.mul_sub]
  omega

/-- **Quadratic identity for an element of order six modulo a prime power.** If $p$ is prime,
$p>3$, $i>0$, and $a$ has order six in $\mathbb{Z}/p^i\mathbb{Z}$, then $a-a^2=1$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, proof of Lemma 13 (p. 20). -/
public theorem sub_sq_eq_one_of_orderOf_eq_six {p i : ℕ} (hp : p.Prime) (hpgt : 3 < p)
    (hi : 0 < i) {a : ZMod (p ^ i)} (ha : orderOf a = 6) : a - a ^ 2 = 1 := by
  let : NeZero (p ^ i) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let ρ := ZMod.castHom (dvd_pow_self p hi.ne') (ZMod p)
  have unit_of_reduction (x : ZMod (p ^ i)) (hx : ρ x ≠ 0) : IsUnit x := by
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp hi]
    intro hd
    apply hx
    rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hd
  have small_ne_zero {m : ℕ} (hm₀ : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 :=
    fun h => (not_le_of_gt hm) (Nat.le_of_dvd hm₀ ((ZMod.natCast_eq_zero_iff _ _).1 h))
  have h₆ : a ^ 6 = 1 := ha ▸ pow_orderOf_eq_one a
  have h₃ : a ^ 3 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by rw [ha]; decide)
  have h₂ : a ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by rw [ha]; decide)
  have hfactor : (a ^ 3 - 1) * (a ^ 3 + 1) = 0 := by linear_combination h₆
  -- The difference between these factors is two, so at least one is a unit.
  have hplus : a ^ 3 + 1 = 0 := by
    by_cases h : ρ (a ^ 3 + 1) = 0
    · have hminus : ρ (a ^ 3 - 1) ≠ 0 := by
        intro hm
        simp only [map_add, map_sub, map_one] at h hm
        have ht : (2 : ZMod p) = 0 := by linear_combination h - hm
        exact small_ne_zero (m := 2) (by decide) (by omega) ht
      exact (unit_of_reduction _ hminus).mul_left_cancel (by simpa only [mul_zero] using hfactor)
    · exact False.elim ((sub_ne_zero.mpr h₃)
        ((unit_of_reduction _ h).mul_right_cancel (by simpa only [zero_mul] using hfactor)))
  have hfactor' : (a + 1) * (a ^ 2 - a + 1) = 0 := by linear_combination hplus
  -- If a + 1 vanished modulo p, the other factor would reduce to three.
  have hunit : IsUnit (a + 1) := by
    apply unit_of_reduction
    intro h
    have hneg : ρ a = -1 := eq_neg_of_add_eq_zero_left (by simpa only [map_add, map_one] using h)
    have hpoly : ρ (a ^ 2 - a + 1) ≠ 0 := by
      have hv : ρ (a ^ 2 - a + 1) = (3 : ZMod p) := by
        simp only [map_add, map_sub, map_pow, map_one, hneg]
        ring
      rw [hv]
      exact small_ne_zero (m := 3) (by decide) hpgt
    have ha' : a + 1 = 0 :=
      (unit_of_reduction _ hpoly).mul_right_cancel (by simpa only [zero_mul] using hfactor')
    exact h₂ (by rw [eq_neg_of_add_eq_zero_left ha']; ring)
  have hz : a ^ 2 - a + 1 = 0 :=
    hunit.mul_left_cancel (by simpa only [mul_zero] using hfactor')
  linear_combination -hz

/-- **Digit differences for a base of order $6p^j$ modulo $p^i$.** Let $p$ be a prime with
$p \equiv 1 \pmod 6$, let $i$ and $j$ be natural numbers, and put $n = p^i$ and $Q = p^j$. Let
$B < n$ be a natural number whose multiplicative order modulo $n$ is $6Q$, let $f \in \{1, -1\}$,
and let $d$ and $e$ be natural numbers with $d \equiv 2fQ \pmod{6Q}$ and $e \equiv fQ \pmod{6Q}$.
For natural $s$ write $r_s = \lfloor B^{s+1}/n \rfloor \bmod B$ for the $s$-th base-$B$ digit of
$1/n$, and put $D = n(r_e - r_d)$. Then $D = B + (B^{d+1} \bmod n) - (B^{e+1} \bmod n)$, and
$D = 0$ or $D = n$.

The statement is made for all natural numbers $i$ and $j$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 14 (`integers-2025-A26-lem-14`). -/
public theorem repetend_digit_sub_mem_zero_n (p i j B d e : ℕ) (f : ℤ) (hp : p.Prime)
    (hp6 : p % 6 = 1)
    (hBn : B < p ^ i) (hB : orderOf (B : ZMod (p ^ i)) = 6 * p ^ j) (hf : f = 1 ∨ f = -1)
    (hd : (d : ℤ) ≡ 2 * f * p ^ j [ZMOD 6 * p ^ j]) (he : (e : ℤ) ≡ f * p ^ j [ZMOD 6 * p ^ j]) :
    let n := p ^ i
    let D : ℤ := (n : ℤ) * (((B ^ (e + 1) / n % B : ℕ) : ℤ) - (B ^ (d + 1) / n % B : ℕ))
    D = B + (B ^ (d + 1) % n : ℕ) - (B ^ (e + 1) % n : ℕ) ∧ (D = 0 ∨ D = n) := by
  intro n D
  have hQ : 0 < p ^ j := pow_pos hp.pos j
  have hi : 0 < i := by
    by_contra! h
    have hi₀ : i = 0 := by omega
    subst i
    rw [pow_zero, Subsingleton.elim (B : ZMod 1) 1, orderOf_one] at hB
    omega
  have hn : 0 < n := pow_pos hp.pos i
  let : Fact (1 < n) := ⟨Nat.one_lt_pow hi.ne' hp.one_lt⟩
  have hBu : IsUnit (B : ZMod n) := (orderOf_pos_iff.mp (by rw [hB]; omega)).isUnit
  have hpgt : 3 < p := by have := hp.two_le; omega
  -- Represent ±1 by 1 or 5 modulo six before reducing the exponents.
  let k : ℕ := if f = 1 then 1 else 5
  have hk : (k : ℤ) * p ^ j ≡ f * p ^ j [ZMOD 6 * p ^ j] := by
    rcases hf with rfl | rfl
    · simp [k]
    · rw [Int.modEq_iff_dvd]
      refine ⟨-1, ?_⟩
      norm_num [k]
      ring
  have hd' : d ≡ 2 * k * p ^ j [MOD 6 * p ^ j] := by
    have h₂ : (2 * f * p ^ j : ℤ) ≡ 2 * (k : ℤ) * p ^ j [ZMOD 6 * p ^ j] := by
      simpa only [mul_assoc] using hk.symm.mul_left 2
    apply Int.natCast_modEq_iff.1
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hd.trans h₂
  have he' : e ≡ k * p ^ j [MOD 6 * p ^ j] := by
    apply Int.natCast_modEq_iff.1
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using he.trans hk.symm
  have hperiod : (B : ZMod n) ^ (6 * p ^ j) = 1 := hB ▸ pow_orderOf_eq_one (B : ZMod n)
  have hA : orderOf ((B : ZMod n) ^ (p ^ j)) = 6 := by
    rw [orderOf_pow_of_dvd hQ.ne' (by rw [hB]; exact dvd_mul_left _ _), hB,
      Nat.mul_comm 6, Nat.mul_div_cancel_left _ hQ]
  let A := (B : ZMod n) ^ (k * p ^ j)
  have hA' : orderOf A = 6 := by
    have hcop : (orderOf ((B : ZMod n) ^ (p ^ j))).Coprime k := by
      rw [hA]
      rcases hf with rfl | rfl <;> decide
    dsimp [A]
    rw [mul_comm k, pow_mul, hcop.orderOf_pow, hA]
  have heD : (B : ZMod n) ^ e = A := pow_eq_pow_of_modEq he' hperiod
  have hdD : (B : ZMod n) ^ d = A ^ 2 := by
    rw [pow_eq_pow_of_modEq hd' hperiod, show 2 * k * p ^ j = (k * p ^ j) * 2 by ring, pow_mul]
  have hrel : (B : ZMod n) ^ e = (B : ZMod n) ^ d + 1 := by
    rw [heD, hdD]
    linear_combination sub_sq_eq_one_of_orderOf_eq_six hp hpgt hi hA'
  -- No wraparound is possible when adding one to the residue of B^d: B^e is a unit.
  have hmod := congrArg ZMod.val hrel
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add,
    ZMod.val_natCast, ZMod.val_natCast, Nat.add_mod (B ^ d) 1 n,
    Nat.mod_eq_of_lt (show 1 < n from Fact.out)] at hmod
  have he₀ : B ^ e % n ≠ 0 := by
    intro h
    apply (hBu.pow e).ne_zero
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h, Nat.cast_zero]
  have hres : B ^ e % n = B ^ d % n + 1 := by
    have hv := Nat.mod_lt (B ^ d) hn
    have hlt : B ^ d % n + 1 < n := by
      by_contra! h
      rw [show B ^ d % n + 1 = n by omega, Nat.mod_self] at hmod
      exact he₀ hmod
    simpa only [Nat.mod_eq_of_lt hlt] using hmod
  have hD : D = B + (B ^ (d + 1) % n : ℕ) - (B ^ (e + 1) % n : ℕ) := by
    have h := repetend_digit_sub_eq n B 1 1 d e hn
    have hBn' : B < n := hBn
    simp only [Nat.mul_one, Nat.one_mul, pow_one, Nat.mod_eq_of_lt hBn', hres, Nat.cast_add,
      Nat.cast_one] at h
    linear_combination h
  refine ⟨hD, ?_⟩
  have hlo : -(n : ℤ) < D := by
    rw [hD]
    have := Nat.mod_lt (B ^ (e + 1)) hn
    omega
  have hhi : D < 2 * (n : ℤ) := by
    rw [hD]
    have := Nat.mod_lt (B ^ (d + 1)) hn
    omega
  let t : ℤ := (B ^ (e + 1) / n % B : ℕ) - (B ^ (d + 1) / n % B : ℕ)
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have ht₀ : -1 < t := by
    apply (mul_lt_mul_iff_of_pos_left hnz).mp
    simpa only [mul_neg_one] using hlo
  have ht₂ : t < 2 := by
    apply (mul_lt_mul_iff_of_pos_left hnz).mp
    rwa [mul_comm (n : ℤ) 2]
  obtain ht | ht : t = 0 ∨ t = 1 := by omega
  · left
    change (n : ℤ) * t = 0
    simp [ht]
  · right
    change (n : ℤ) * t = n
    simp [ht]

end MetaMathlibExt
