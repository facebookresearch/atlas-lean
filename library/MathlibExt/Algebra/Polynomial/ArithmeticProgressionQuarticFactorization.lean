/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The arithmetic-progression quartic cannot split into quadratics

Eliminating the middle coefficients of two hypothetical factors gives a square represented by
`125 M⁴ + 50 M² n² + n⁴`. Two successive factorizations of differences of squares descend to
a representation with a strictly smaller positive `M`. When `d = 0` the quartic is `a Φ₅`, and
the prime `Φ₅` of degree four divides neither quadratic factor.
-/

open Polynomial

namespace MetaMathlibExt

private lemma coprime_of_no_prime {a b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → False) : a.Coprime b := by
  change a.gcd b = 1
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  exact h p hp (hd.trans (Nat.gcd_dvd_left ..)) (hd.trans (Nat.gcd_dvd_right ..))

private lemma no_common {a b p : ℕ} (h : a.Coprime b) (hp : p ≠ 1)
    (ha : p ∣ a) (hb : p ∣ b) : False := by
  have hd := Nat.dvd_gcd ha hb
  rw [h.gcd_eq_one] at hd
  exact hp (Nat.dvd_one.mp hd)

-- A prime power dividing a product of coprime numbers lies entirely on one side.
private lemma split_fourth {m a b : ℕ} (hc : a.Coprime b)
    (hab : a * b = 125 * m ^ 4) : ∃ u v : ℕ, u * v = m ∧
      (a = 125 * u ^ 4 ∧ b = v ^ 4 ∨ b = 125 * u ^ 4 ∧ a = v ^ 4) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, 1, by simp, ?_⟩
    rcases Nat.mul_eq_zero.mp (by simpa using hab) with rfl | rfl
    · exact Or.inl ⟨by simp, by simpa using Nat.coprime_zero_left _ |>.mp hc⟩
    · exact Or.inr ⟨by simp, by simpa using Nat.coprime_zero_right _ |>.mp hc⟩
  induction m using Nat.strong_induction_on generalizing a b with
  | ind m ih =>
    by_cases h1 : m = 1
    · subst m
      norm_num at hab
      have hd : a ∣ 125 := ⟨b, hab.symm⟩
      have hmem := Nat.mem_divisors.mpr ⟨hd, by decide⟩
      rw [show (125 : ℕ).divisors = {1, 5, 25, 125} by decide] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      refine ⟨1, 1, rfl, ?_⟩
      rcases hmem with rfl | rfl | rfl | rfl <;> norm_num at hab ⊢
      all_goals first
        | omega
        | exfalso; exact no_common hc Nat.prime_five.ne_one (by decide) (by omega)
    obtain ⟨p, hp, t, rfl⟩ := Nat.exists_prime_and_dvd h1
    have ht : 0 < t := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hm
    have hlt : t < p * t := by nlinarith [hp.two_le, Nat.mul_le_mul_right t hp.two_le]
    have peel (A B : ℕ) (c : A.Coprime B) (e : A * B = 125 * (p * t) ^ 4) (ha : p ∣ A) :
        ∃ u v : ℕ, u * v = p * t ∧
          (A = 125 * u ^ 4 ∧ B = v ^ 4 ∨ B = 125 * u ^ 4 ∧ A = v ^ 4) := by
      have cn := (hp.coprime_iff_not_dvd.mpr (no_common c hp.ne_one ha)).pow_left 4
      have hd : p ^ 4 ∣ A * B := ⟨125 * t ^ 4, by rw [e]; ring⟩
      obtain ⟨A', hA⟩ := cn.dvd_of_dvd_mul_right hd
      have e' : A' * B = 125 * t ^ 4 := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 4)
        calc p ^ 4 * (A' * B) = A * B := by rw [hA]; ring
          _ = _ := by rw [e]; ring
      obtain ⟨i, j, hij, hh⟩ := ih t hlt (c.coprime_dvd_left (hA ▸ dvd_mul_left _ _)) e' ht
      rcases hh with ⟨hi, hj⟩ | ⟨hj, hi⟩
      · refine ⟨p * i, j, by rw [mul_assoc, hij], Or.inl ⟨?_, hj⟩⟩
        rw [hA, hi]; ring
      · refine ⟨i, p * j, by rw [mul_left_comm, hij], Or.inr ⟨hj, ?_⟩⟩
        rw [hA, hi]; ring
    have hd : p ∣ a * b := ⟨125 * p ^ 3 * t ^ 4, by rw [hab]; ring⟩
    rcases hp.dvd_mul.mp hd with ha | hb
    · exact peel a b hc hab ha
    · obtain ⟨u, v, e, h⟩ := peel b a hc.symm (by rwa [mul_comm b a]) hb
      exact ⟨u, v, e, h.symm⟩

-- Write a difference of squares as a coprime product. The center is congruent to `w²`
-- modulo `5m`, which makes the same argument apply in both halves of the descent.
private lemma split_difference {w m y : ℕ} (c : w.Coprime (5 * m)) (t : ℤ)
    (he : ((w : ℤ) ^ 2 + t * (5 * (m : ℤ)) ^ 2) ^ 2 = y ^ 2 + 500 * (m : ℤ) ^ 4) :
    ∃ u v : ℕ, u * v = m ∧ v.Coprime (5 * u) ∧
      |(w : ℤ) ^ 2 + t * (5 * (m : ℤ)) ^ 2| = 125 * (u : ℤ) ^ 4 + (v : ℤ) ^ 4 := by
  let X := (w : ℤ) ^ 2 + t * (5 * (m : ℤ)) ^ 2
  let x := X.natAbs
  have hx : (x : ℤ) = |X| := Int.natCast_natAbs _
  have e : x ^ 2 = y ^ 2 + 500 * m ^ 4 := by
    exact_mod_cast (show (x : ℤ) ^ 2 = (y : ℤ) ^ 2 + 500 * (m : ℤ) ^ 4 by
      rw [hx, sq_abs]; exact he)
  have he2 : (x : ZMod 2) ^ 2 = (y : ZMod 2) ^ 2 + 500 * (m : ZMod 2) ^ 4 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) e
  have mod2 := (ZMod.natCast_eq_natCast_iff x y 2).mp
    ((by decide : ∀ a b z : ZMod 2, a ^ 2 = b ^ 2 + 500 * z ^ 4 → a = b) _ _ _ he2)
  change x % 2 = y % 2 at mod2
  have hy : y ≤ x := by nlinarith only [e, Nat.zero_le (500 * m ^ 4)]
  let A := (x - y) / 2
  let B := A + y
  have hsum : A + B = x := by dsimp [A, B]; omega
  have hprod : A * B = 125 * m ^ 4 := by dsimp [B] at hsum ⊢; rw [← hsum] at e; nlinarith only [e]
  have hc : A.Coprime B := by
    apply coprime_of_no_prime
    intro p hp hA hB
    have hpm : p ∣ 5 * m := by
      apply hp.dvd_of_dvd_pow (n := 4)
      exact (hprod ▸ dvd_mul_of_dvd_left hA B).trans (show 125 * m ^ 4 ∣ (5 * m) ^ 4 from
        ⟨5, by ring⟩)
    have hpx : p ∣ x := hsum ▸ dvd_add hA hB
    have hpi : (p : ℤ) ∣ X := by
      have hi : (p : ℤ) ∣ |X| := hx ▸ (by exact_mod_cast hpx : (p : ℤ) ∣ (x : ℤ))
      simpa using hi
    have hi : (p : ℤ) ∣ 5 * (m : ℤ) := by exact_mod_cast hpm
    have hterm : (p : ℤ) ∣ t * (5 * (m : ℤ)) ^ 2 :=
      dvd_mul_of_dvd_right (hi.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
    have hw : (p : ℤ) ∣ (w : ℤ) ^ 2 := by simpa [X] using dvd_sub hpi hterm
    exact no_common c hp.ne_one (hp.dvd_of_dvd_pow (by exact_mod_cast hw : p ∣ w ^ 2)) hpm
  obtain ⟨u, v, huv, h⟩ := split_fourth hc hprod
  refine ⟨u, v, huv, ?_, ?_⟩
  · have hv : v ∣ v ^ 4 := dvd_pow_self _ (by decide : 4 ≠ 0)
    have hu : 5 * u ∣ 125 * u ^ 4 := ⟨25 * u ^ 3, by ring⟩
    rcases h with ⟨hA, hB⟩ | ⟨hB, hA⟩
    · rw [hA, hB] at hc
      exact (hc.symm.coprime_dvd_left hv).coprime_dvd_right hu
    · rw [hA, hB] at hc
      exact (hc.coprime_dvd_left hv).coprime_dvd_right hu
  · change |X| = _
    rw [← hx]
    have hh : x = 125 * u ^ 4 + v ^ 4 := by
      rcases h with ⟨hA, hB⟩ | ⟨hB, hA⟩ <;> rw [hA, hB] at hsum <;> omega
    exact_mod_cast hh

private lemma divide_square {p k z : ℕ} (hp : p ≠ 0) (he : k ^ 2 = p ^ 2 * z) :
    ∃ b : ℕ, b ^ 2 = z := by
  have hd : p ^ 2 ∣ k ^ 2 := ⟨z, he⟩
  obtain ⟨b, rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp hd
  exact ⟨b, Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hp) 2)
    (by simpa [mul_pow] using he)⟩

-- The sign after the second factorization is fixed modulo eight: the square root `W`
-- is either odd or a multiple of four, and in the latter case both factors are odd.
private lemma sign_of_second_split {i j W : ℕ}
    (hp : W % 2 = 1 ∨ (W % 4 = 0 ∧ (i * j) % 2 = 1))
    (hs : |(W : ℤ) ^ 2 - 50 * ((i : ℤ) * j) ^ 2| = 125 * (i : ℤ) ^ 4 + (j : ℤ) ^ 4) :
    125 * i ^ 4 + 50 * i ^ 2 * j ^ 2 + j ^ 4 = W ^ 2 := by
  rcases le_or_gt 0 ((W : ℤ) ^ 2 - 50 * ((i : ℤ) * j) ^ 2) with h | h
  · rw [abs_of_nonneg h] at hs
    exact_mod_cast (show 125 * (i : ℤ) ^ 4 + 50 * (i : ℤ) ^ 2 * (j : ℤ) ^ 2 + j ^ 4 = W ^ 2 by
      linarith only [hs])
  · rw [abs_of_neg h] at hs
    have e : W ^ 2 + 125 * i ^ 4 + j ^ 4 = 50 * (i * j) ^ 2 := by
      exact_mod_cast (show (W : ℤ) ^ 2 + 125 * (i : ℤ) ^ 4 + (j : ℤ) ^ 4 =
        50 * ((i : ℤ) * j) ^ 2 by linarith only [hs])
    have e8 := congrArg (Nat.cast : ℕ → ZMod 8) e
    push_cast at e8
    have falsify : ∀ a b w : ZMod 8, w ^ 2 + 125 * a ^ 4 + b ^ 4 = 50 * (a * b) ^ 2 →
        ¬ (w.val % 2 = 1 ∨ (w.val % 4 = 0 ∧ (a * b).val % 2 = 1)) := by decide +kernel
    apply False.elim (falsify _ _ _ e8 ?_)
    rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast]
    omega

private lemma no_quartic_square {M n k : ℕ} (hm : 0 < M)
    (he : 125 * M ^ 4 + 50 * M ^ 2 * n ^ 2 + n ^ 4 = k ^ 2) : False := by
  induction M using Nat.strong_induction_on generalizing n k with
  | ind M ih =>
    by_cases hc : n.Coprime M
    · have hn5 : ¬ 5 ∣ n := by
        rintro ⟨b, rfl⟩
        obtain ⟨l, hl⟩ := divide_square Nat.prime_five.ne_zero (k := k)
          (z := 5 * (M ^ 4 + 10 * M ^ 2 * b ^ 2 + 5 * b ^ 4)) (by rw [← he]; ring)
        obtain ⟨j, rfl⟩ := Nat.prime_five.dvd_of_dvd_pow (show 5 ∣ l ^ 2 from ⟨_, hl⟩)
        have hd : 5 ∣ M ^ 4 := by ring_nf at hl; omega
        exact no_common hc Nat.prime_five.ne_one (dvd_mul_right ..)
          (Nat.prime_five.dvd_of_dvd_pow hd)
      have c : n.Coprime (5 * M) := Nat.coprime_mul_iff_right.mpr
        ⟨(Nat.prime_five.coprime_iff_not_dvd.mpr hn5).symm, hc⟩
      have e8 := congrArg (Nat.cast : ℕ → ZMod 8) he
      push_cast at e8
      have parity : ∀ m n k : ZMod 8, 125 * m ^ 4 + 50 * m ^ 2 * n ^ 2 + n ^ 4 = k ^ 2 →
          n.val % 2 = 1 ∨ m.val % 2 = 0 := by decide +kernel
      have hodd : n % 2 = 1 := by
        by_contra hn'
        have hh := parity _ _ _ e8
        simp only [ZMod.val_natCast] at hh
        exact no_common hc Nat.prime_two.ne_one (by omega) (by omega)
      obtain ⟨u, v, huv, cv, hfirst⟩ := split_difference c 1 (y := k) (by
        have hh : 125 * (M : ℤ) ^ 4 + 50 * (M : ℤ) ^ 2 * (n : ℤ) ^ 2 + n ^ 4 = k ^ 2 :=
          by exact_mod_cast he
        linear_combination hh)
      rw [abs_of_nonneg (by positivity)] at hfirst
      have e1 : (n : ℤ) ^ 2 + 25 * ((u : ℤ) * v) ^ 2 = 125 * (u : ℤ) ^ 4 + (v : ℤ) ^ 4 := by
        rw [← huv] at hfirst
        push_cast at hfirst
        linear_combination hfirst
      have hu : 0 < u := Nat.pos_of_mul_pos_right (huv ▸ hm : 0 < u * v)
      have hv : 0 < v := Nat.pos_of_mul_pos_left (huv ▸ hm : 0 < u * v)
      -- Use `s = u/2, W = v` for even `u`, but `s = u, W = 2v` for odd `u`.
      -- In the latter case the first split forces `v` even, still giving strict descent.
      have descend (s W Y : ℕ) (hs : 0 < s) (hlt : s < M) (cw : W.Coprime (5 * s))
          (hp : W % 2 = 1 ∨ W % 4 = 0 ∧ s % 2 = 1)
          (e : ((W : ℤ) ^ 2 + (-2 : ℤ) * (5 * (s : ℤ)) ^ 2) ^ 2 =
            (Y : ℤ) ^ 2 + 500 * (s : ℤ) ^ 4) : False := by
        obtain ⟨i, j, hij, _, hsecond⟩ := split_difference cw (-2) e
        have hi : 0 < i := Nat.pos_of_mul_pos_right (hij ▸ hs : 0 < i * j)
        have hj : 0 < j := Nat.pos_of_mul_pos_left (hij ▸ hs : 0 < i * j)
        have hc' : |(W : ℤ) ^ 2 - 50 * ((i : ℤ) * j) ^ 2| =
            125 * (i : ℤ) ^ 4 + (j : ℤ) ^ 4 := by
          rw [← hij] at hsecond
          push_cast at hsecond
          convert hsecond using 2
          ring
        exact ih i ((Nat.le_mul_of_pos_right i hj).trans_lt (hij ▸ hlt)) hi
          (sign_of_second_split (hij ▸ hp) hc')
      by_cases h2 : 2 ∣ u
      · obtain ⟨s, rfl⟩ := h2
        have hs : 0 < s := by omega
        have hl : s < M := by have := Nat.le_mul_of_pos_right (2 * s) hv; omega
        have cw := cv.coprime_dvd_right (show 5 * s ∣ 5 * (2 * s) from ⟨2, by ring⟩)
        have cv2 : ¬ 2 ∣ v := fun h => no_common cv Nat.prime_two.ne_one h ⟨5 * s, by ring⟩
        apply descend s v n hs hl cw (Or.inl (by omega))
        push_cast at e1
        linear_combination -e1
      · have e8' := congrArg (Int.cast : ℤ → ZMod 8) e1
        push_cast at e8'
        have ob : ∀ n u v : ZMod 8, n ^ 2 + 25 * (u * v) ^ 2 = 125 * u ^ 4 + v ^ 4 →
            n.val % 2 = 1 → u.val % 2 = 1 → v.val % 2 = 0 := by decide +kernel
        have hv2 : v % 2 = 0 := by
          have hh := ob _ _ _ e8'
          simp only [ZMod.val_natCast] at hh
          omega
        have hl : u < M := by have := Nat.mul_le_mul_left u (show 2 ≤ v by omega); omega
        have c2 : Nat.Coprime 2 (5 * u) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        apply descend u (2 * v) (4 * n) hu hl (Nat.coprime_mul_iff_left.mpr ⟨c2, cv⟩)
          (Or.inr ⟨by omega, by omega⟩)
        push_cast
        linear_combination -16 * e1
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n.gcd M ≠ 1 from hc)
      obtain ⟨b, hb⟩ := hd.trans (Nat.gcd_dvd_left n M)
      obtain ⟨a, ha⟩ := hd.trans (Nat.gcd_dvd_right n M)
      have ha' : 0 < a := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at ha; omega
      have hl : a < M := by rw [ha]; nlinarith [Nat.mul_le_mul_right a hp.two_le]
      let z := 125 * a ^ 4 + 50 * a ^ 2 * b ^ 2 + b ^ 4
      obtain ⟨l, h⟩ := divide_square hp.ne_zero (k := k) (z := p ^ 2 * z) (by
        rw [← he, ha, hb]; dsimp [z]; ring)
      obtain ⟨j, hj⟩ := divide_square hp.ne_zero h
      exact ih a hl ha' hj.symm

-- Eliminate the two linear coefficients. Neither information about roots nor a choice of
-- signs for the factors is needed, since the resulting equation contains only even powers.
private lemma coefficient_obstruction (a d p q r u v w : ℤ) (hd : d ≠ 0) (hx0 : a + 2 * d ≠ 0)
    (e4 : p * u = a) (e3 : p * v + q * u = a + d)
    (e2 : p * w + q * v + r * u = a + 2 * d) (e1 : q * w + r * v = a + 3 * d)
    (e0 : r * w = a + 4 * d) : False := by
  let A := r - p
  let B := w - u
  let s := A * B
  let D := A * u - B * p
  let x := a + 2 * d
  have hsum : A * u + B * p = 4 * d - s := by dsimp [A, B, s]; linear_combination e0 - e4
  have hprod : q * v = s - x := by dsimp [s, A, B, x]; linear_combination e2 - e0 - e4
  have hdiff : q * B + A * v = 2 * d := by dsimp [A, B]; linear_combination e1 - e3
  have hq : D * q = A * (x - d) - 2 * d * p := by
    dsimp [D, x]; linear_combination A * e3 - p * hdiff
  have hv : -D * v = B * (x - d) - 2 * d * u := by
    dsimp [D, x]; linear_combination B * e3 - u * hdiff
  have hpu : p * u = x - 2 * d := by dsimp [x]; linear_combination e4
  have h₁ : D ^ 2 * (x - s) =
      s * (x - d) ^ 2 - 2 * d * (x - d) * (4 * d - s) + 4 * d ^ 2 * (x - 2 * d) := by
    calc D ^ 2 * (x - s) = (D * q) * (-D * v) := by linear_combination D ^ 2 * hprod
      _ = _ := by rw [hq, hv, ← hsum, ← hpu]; dsimp [s]; ring
  have h₂ : D ^ 2 = s ^ 2 - 4 * x * s + 16 * d ^ 2 := by
    calc D ^ 2 = (A * u + B * p) ^ 2 - 4 * s * (p * u) := by dsimp [D, s]; ring
      _ = _ := by rw [hsum, hpu]; ring
  have h₃ : 5 * (4 * x - 3 * s) * D ^ 2 = s ^ 3 := by
    linear_combination 16 * h₁ + (s + 4 * x) * h₂
  have hs : s ≠ 0 := by
    intro h
    rw [h] at h₃ h₂
    have hD : D = 0 := by simpa [x, hx0] using h₃
    rw [hD] at h₂
    exact hd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith))
  have he : 125 * s ^ 4 + 50 * s ^ 2 * (5 * D) ^ 2 + (5 * D) ^ 4 = (100 * d * D) ^ 2 := by
    linear_combination 125 * (5 * D ^ 2 * h₂ - s * h₃)
  have natEq : 125 * s.natAbs ^ 4 + 50 * s.natAbs ^ 2 * (5 * D).natAbs ^ 2 +
      (5 * D).natAbs ^ 4 = (100 * d * D).natAbs ^ 2 := by
    exact_mod_cast (show 125 * (s.natAbs : ℤ) ^ 4 + 50 * (s.natAbs : ℤ) ^ 2 *
        ((5 * D).natAbs : ℤ) ^ 2 + ((5 * D).natAbs : ℤ) ^ 4 = ((100 * d * D).natAbs : ℤ) ^ 2 by
      simpa only [Int.natCast_natAbs, show 4 = 2 * 2 by decide, pow_mul, sq_abs] using he)
  exact no_quartic_square (Int.natAbs_pos.mpr hs) natEq

/-- **The arithmetic-progression quartic is not a product of two quadratics.** Let $a$, $d$ be
nonnegative integers. Then the polynomial
$a x^4 + (a + d) x^3 + (a + 2d) x^2 + (a + 3d) x + (a + 4d)$ is not the product of two
polynomials of degree $2$ in $\mathbb{Z}[x]$.

The cited result, for coprime $a$, $d$ with $0 < d \le a$, is the special case. A product of
two quadratics has $a \ne 0$, the elimination argument uses neither $d \le a$ nor coprimality,
and for $d = 0$ the polynomial is $a \Phi_5(x)$, where $\Phi_5$ is irreducible of degree $4$.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Theorem 4
(`integers-2026-A92-thm-4`). -/
public theorem arithProgPoly_four_not_mul_quadratics {a d : ℕ} :
    ¬ ∃ g h : ℤ[X], g.natDegree = 2 ∧ h.natDegree = 2 ∧
      ∑ i ∈ Finset.range 5, C ((a : ℤ) + i * d) * X ^ (4 - i) = g * h := by
  rintro ⟨g, h, hg, hh, he⟩
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh
  -- `d = 0`: the polynomial is `a * Φ₅`, and `Φ₅` is prime in `ℤ[X]` of degree `4`.
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hcyc : ∑ i ∈ Finset.range 5, C ((a : ℤ) + i * (0 : ℕ)) * X ^ (4 - i) =
        C (a : ℤ) * cyclotomic 5 ℤ := by
      rw [cyclotomic_prime, Finset.mul_sum,
        ← Finset.sum_range_reflect (fun i ↦ C (a : ℤ) * X ^ i) 5]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have hprime : Prime (cyclotomic 5 ℤ) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (cyclotomic.irreducible (by norm_num))
    have hdvd : cyclotomic 5 ℤ ∣ g * h := he ▸ hcyc ▸ dvd_mul_left _ _
    have hdeg : (cyclotomic 5 ℤ).natDegree = 4 := by
      rw [natDegree_cyclotomic, Nat.totient_prime Nat.prime_five]
    rcases hprime.dvd_or_dvd hdvd with h1 | h1
    · have := natDegree_le_of_dvd h1 hg0; omega
    · have := natDegree_le_of_dvd h1 hh0; omega
  have coeff := fun k : ℕ => congrArg (fun f : ℤ[X] => f.coeff k) he
  have g3 := coeff_eq_zero_of_natDegree_lt (p := g) (show g.natDegree < 3 by omega)
  have g4 := coeff_eq_zero_of_natDegree_lt (p := g) (show g.natDegree < 4 by omega)
  have h3 := coeff_eq_zero_of_natDegree_lt (p := h) (show h.natDegree < 3 by omega)
  have h4 := coeff_eq_zero_of_natDegree_lt (p := h) (show h.natDegree < 4 by omega)
  have e0 := coeff 0
  have e1 := coeff 1
  have e2 := coeff 2
  have e3 := coeff 3
  have e4 := coeff 4
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at e0 e1 e2 e3 e4
  simp only [coeff_mul] at e0 e1 e2 e3 e4
  have H1 : Finset.antidiagonal (1 : ℕ) =
      {(0, 1), (1, 0)} := by decide
  have H2 : Finset.antidiagonal (2 : ℕ) =
      {(0, 2), (1, 1), (2, 0)} := by decide
  have H3 : Finset.antidiagonal (3 : ℕ) =
      {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have H4 : Finset.antidiagonal (4 : ℕ) =
      {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
  norm_num [Finset.sum_range_succ, H1, H2, H3, H4, g3, g4, h3, h4] at e0 e1 e2 e3 e4
  have hpu : g.coeff 2 * h.coeff 2 = (a : ℤ) := by linear_combination -e4
  have hg2 : g.coeff 2 ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hg0; rwa [leadingCoeff, hg] at this
  have hh2 : h.coeff 2 ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hh0; rwa [leadingCoeff, hh] at this
  have ha : (0 : ℤ) < a := by
    rw [← hpu]
    exact lt_of_le_of_ne (by rw [hpu]; positivity) (mul_ne_zero hg2 hh2).symm
  exact coefficient_obstruction a d (g.coeff 2) (g.coeff 1) (g.coeff 0) (h.coeff 2)
    (h.coeff 1) (h.coeff 0) (by exact_mod_cast hd.ne') (by positivity)
    (by linear_combination -e4) (by linear_combination -e3) (by linear_combination -e2)
    (by linear_combination -e1) (by linear_combination -e0)

end MetaMathlibExt
